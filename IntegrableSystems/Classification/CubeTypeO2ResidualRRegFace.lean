module

public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegEdge

/-!
# Theorem 91.5: Exclusion of Face Types `(F)`

Paper: `docs/conjectures/o2-jet-tower.md` §91 (Lemma 91.1, Proposition 91.2, Theorem 91.3,
Proposition 91.4, Theorem 91.5).

We prove that an irreducible full-support split multiaffine rule `R` with `GenericAgree (evalP R)`
cannot have a `SplitDatum R` of face type (`IsFaceP`, `IsFaceQ`, or `IsFaceR`):
* `formalPairCons_facep_restrict` (Lemma 91.1): face reduction for pairs on face-p.
* `facep_kernel_zero` (Proposition 91.2, rigidity half): formal pair kernel on face-p.
* `not_facep` and `not_facer` (Theorem 91.3): face-p directly and face-r via `psRev`.
* `faceq_kernel_zero` (Proposition 91.4, rigidity half + `degreeOf 0 ≤ 1` killing `κ = 1`).
* `not_faceq` and `not_face` (Theorem 91.5).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualRReg

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2PairTower
open IntegrableSystems.CubeType.O2Thm12FirstJet
open IntegrableSystems.CubeType.O2ConjS1
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K]

/-! ## Small polynomial helpers -/

private theorem notMem_vars_of_pderiv_eq_zero [CharZero K] {σ : Type*} [DecidableEq σ]
    {v : σ} {p : MvPolynomial σ K} (hp : pderiv v p = 0) : v ∉ p.vars := by
  intro hv
  rw [mem_vars_iff_mem_support] at hv
  obtain ⟨m, hm, hmv⟩ := hv
  have hmv' : m v ≠ 0 := Finsupp.mem_support_iff.mp hmv
  have h0 : (pderiv v p).coeff (m - Finsupp.single v 1) = 0 := by rw [hp]; simp
  rw [coeff_pderiv] at h0
  have hsub : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hj : v = j
    · subst hj; simp only [ite_true]; omega
    · simp [hj]
  rw [hsub] at h0
  have hne : (m v : K) ≠ 0 := Nat.cast_ne_zero.mpr hmv'
  have hcoeff : p.coeff m ≠ 0 := mem_support_iff.mp hm
  have hm1 : ((m - Finsupp.single v 1 : σ →₀ ℕ) v + 1 : ℕ) = m v := by
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, ite_true]; omega
  rw [← Nat.cast_add_one, hm1] at h0
  exact mul_ne_zero hcoeff hne h0

private theorem pderiv_aeval_zero_face {σ τ : Type*} [DecidableEq τ]
    (j : τ) (f : σ → MvPolynomial τ K) (hf : ∀ i, pderiv j (f i) = 0)
    (q : MvPolynomial σ K) : pderiv j (aeval f q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a i ha => rw [map_mul, pderiv_mul, ha, aeval_X, hf i, mul_zero, zero_mul, add_zero]

private theorem pderiv_aeval_chain_fin2 (j : Fin 11) (c : K)
    (f : Fin 2 → MvPolynomial (Fin 11) K)
    (hf0 : pderiv j (f 0) = 0) (hf1 : pderiv j (f 1) = C c)
    (q : MvPolynomial (Fin 2) K) :
    pderiv j (aeval f q) = C c * aeval f (pderiv 1 q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, mul_add]
  | mul_X a i ha =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, ha, aeval_X, pderiv_X]
    fin_cases i
    · simp [hf0]; ring
    · simp [hf1]; ring

private theorem pderiv_aeval_var_fin7 (j : Fin 11) (k : Fin 7)
    (f : Fin 7 → MvPolynomial (Fin 11) K)
    (hfk : pderiv j (f k) = 1) (hfne : ∀ i : Fin 7, i ≠ k → pderiv j (f i) = 0)
    (q : MvPolynomial (Fin 7) K) :
    pderiv j (aeval f q) = aeval f (pderiv k q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, ha, aeval_X, pderiv_X]
    by_cases hik : i = k
    · subst hik; simp [hfk]
    · simp [hik, hfne i hik]

private theorem pderiv_aeval_lin_fin2 (j : Fin 2) (a b : K)
    (f : Fin 2 → MvPolynomial (Fin 2) K)
    (hf0 : pderiv j (f 0) = C a) (hf1 : pderiv j (f 1) = C b)
    (q : MvPolynomial (Fin 2) K) :
    pderiv j (aeval f q) = C a * aeval f (pderiv 0 q) + C b * aeval f (pderiv 1 q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr => rw [map_add, map_add, map_add, map_add, map_add, map_add, hp, hr]; ring
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, pderiv_mul, map_add, map_add, map_mul, map_mul,
      map_mul, map_mul, hp, aeval_X, pderiv_X, pderiv_X]
    fin_cases i
    · simp [hf0]; ring
    · simp [hf1]; ring

private theorem pderiv_aeval_subst_fin7_face (j : Fin 7)
    (f : Fin 7 → MvPolynomial (Fin 7) K)
    (hfj : f j = X j) (hfne : ∀ i : Fin 7, i ≠ j → pderiv j (f i) = 0)
    (q : MvPolynomial (Fin 7) K) :
    pderiv j (aeval f q) = aeval f (pderiv j q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, ha, aeval_X, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp [hfj]
    · simp [hij, hfne i hij]

private theorem isHomogeneous_pderiv {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ K} {n : ℕ}
    (hp : p.IsHomogeneous n) (v : σ) : (pderiv v p).IsHomogeneous (n - 1) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have hc : p.coeff (d + Finsupp.single v 1) ≠ 0 := fun h0 => hd (by rw [h0, zero_mul])
  have hdeg := hp hc
  have h1 : (Finsupp.weight (1 : σ → ℕ)) (Finsupp.single v 1) = 1 := by
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  rw [map_add, h1] at hdeg
  omega

private theorem isHomogeneous_eval_smul {σ : Type*} [Fintype σ] {p : MvPolynomial σ K} {n : ℕ}
    (hp : p.IsHomogeneous n) (c : K) (x : σ → K) : eval (c • x) p = c ^ n * eval x p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg := hp (mem_support_iff.mp hd)
  rw [monomial_eq, map_mul, eval_C, map_mul, eval_C,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod]
  simp only [map_pow, eval_X, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ i : σ, d i = n := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
    simpa using hdeg
  rw [hsum]; ring

private theorem isHomogeneous_eval_zero {σ : Type*} [Fintype σ] {p : MvPolynomial σ K} {n : ℕ}
    (hp : p.IsHomogeneous n) (hn : 0 < n) : eval 0 p = 0 := by
  have h := isHomogeneous_eval_smul hp 0 (0 : σ → K)
  simpa [zero_pow (by omega : n ≠ 0)] using h

private theorem pderiv_comm_face {σ : Type*} [DecidableEq σ] (i j : σ) (p : MvPolynomial σ K) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  ext m
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [Finsupp.add_apply, Finsupp.single_apply, hij, Ne.symm hij]; ring

private theorem eval_pderiv7_trAt_loPt [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {a₀ a₁ a₂ a₃ : K} (hPv : eval ![a₀, a₁, a₂, 0] (levelPivot R) ≠ 0) :
    eval 0 (pderiv 7 (trAt (O2MainConditional.loPt a₀ a₁ a₂ a₃) R)) ≠ 0 := by
  change eval (fun _ => (0 : K)) (pderiv 7 (trAt _ R)) ≠ 0
  have := grad_trAt_zero hR (O2MainConditional.loPt a₀ a₁ a₂ a₃) 7; unfold O2Thm5Segre.grad at this; rw [this]
  have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
    rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
    · simp [levelMap]
    · intro b _ hb; rw [ite_eq_right_iff]; intro h; exfalso; revert hb h; fin_cases b <;> decide
    · intro h; exact absurd (Finset.mem_univ _) h
  have hl : O2MainConditional.loPt a₀ a₁ a₂ a₃ = ![a₀, a₁, a₂, a₃] ∘ levelMap := by
    funext i; fin_cases i <;> simp [O2MainConditional.loPt, levelMap]
  have he : eval (O2MainConditional.loPt a₀ a₁ a₂ a₃) (pderiv 7 R) = eval ![a₀, a₁, a₂, a₃] (levelPivot R) := by
    rw [← h7, eval_rename, hl]
  rw [he, eval_levelPivot_indep hR]; exact hPv

/-- If `p : MvPolynomial (Fin 7) K` vanishes on the hyperplane `X 6 = α X 0 + β X 2 + γ X 3`,
then `X 6 - C α * X 0 - C β * X 2 - C γ * X 3` divides `p`. -/
private theorem dvd_of_eval_hyperplane [Infinite K] (α β γ : K) (p : MvPolynomial (Fin 7) K)
    (hp : ∀ t : Fin 6 → K,
      eval (Fin.snoc t (α * t 0 + β * t 2 + γ * t 3)) p = 0) :
    ∃ M : MvPolynomial (Fin 7) K,
      p = (X 6 - C α * X 0 - C β * X 2 - C γ * X 3) * M := by
  let sw : Fin 7 → Fin 7 := Equiv.swap (0 : Fin 7) 6
  have hsw : Function.Involutive sw := fun i => Equiv.swap_apply_self 0 6 i
  let e := MvPolynomial.finSuccEquiv K 6
  let L : MvPolynomial (Fin 6) K := C α * X 5 + C β * X 1 + C γ * X 2
  have heC : ∀ c : K, e (C c) = Polynomial.C (C c) := fun c => by
    change e (algebraMap K (MvPolynomial (Fin 7) K) c) = Polynomial.C (C c)
    rw [AlgEquiv.commutes]
    rfl
  have hroot : Polynomial.IsRoot (e (rename sw p)) L := by
    rw [Polynomial.IsRoot]
    refine MvPolynomial.funext fun t => ?_
    rw [map_zero]
    have hev : ∀ q : MvPolynomial (Fin 7) K,
        eval t (Polynomial.eval L (e q)) = eval (Fin.cons (eval t L) t) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => rw [heC, Polynomial.eval_C, eval_C, eval_C]
      | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, Polynomial.eval_mul, map_mul, map_mul, ha, eval_X]
        apply congrArg (fun z : K => eval (Fin.cons (eval t L) t) a * z)
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [e, finSuccEquiv_X_zero]
        · simp [e, finSuccEquiv_X_succ]
    rw [hev (rename sw p), eval_rename]
    have hL : eval t L = α * t 5 + β * t 1 + γ * t 2 := by simp [L]
    let t' : Fin 6 → K := ![t 5, t 0, t 1, t 2, t 3, t 4]
    have harg : (Fin.cons (eval t L) t ∘ sw) = Fin.snoc t' (α * t' 0 + β * t' 2 + γ * t' 3) := by
      funext i; fin_cases i <;> simp [sw, t', hL, Fin.snoc, Fin.cons, Equiv.swap_apply_def] <;> rfl
    rw [harg]
    exact hp t'
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨rename sw (e.symm q), ?_⟩
  have h1 : rename sw p = (X 0 - C α * X 6 - C β * X 2 - C γ * X 3) * e.symm q := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply, hq]
    congr 1
    simp only [map_sub, map_mul, heC,
      show (6 : Fin 7) = (5 : Fin 6).succ from rfl,
      show (2 : Fin 7) = (1 : Fin 6).succ from rfl,
      show (3 : Fin 7) = (2 : Fin 6).succ from rfl,
      e, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    simp only [L, map_add, map_mul]
    ring
  have h2 := congrArg (rename sw) h1
  rw [rename_rename, show sw ∘ sw = id from funext hsw, rename_id, AlgHom.id_apply, map_mul] at h2
  rw [h2]; congr 1
  simp [sw, Equiv.swap_apply_def]

/-! ## Lemma 91.1: Face-p reduction for formal pairs -/

/-- **Lemma 91.1 (face reduction for pairs, with `X₀` as a parameter)**:
if `(f_lo, f_up)` is a consistent formal pair with `psRestrictF {0} f_lo = 0`,
then `(psRestrictF {0, 1, 4, 5} f_lo, psRestrictF {1, 4, 5} f_up)` is also consistent. -/
theorem formalPairCons_facep_restrict {f_lo f_up : PS 7 K}
    (hcons : FormalPairCons f_lo f_up) (hres0 : psRestrictF {0} f_lo = 0) :
    FormalPairCons (psRestrictF {0, 1, 4, 5} f_lo) (psRestrictF {1, 4, 5} f_up) := by
  let F_lo := psRestrictF {0, 1, 4, 5} f_lo
  let F_up := psRestrictF {1, 4, 5} f_up
  -- First, `topPS F_lo F_up 0 = topPS F_lo F_up 1` identically!
  have htop01 : topPS F_lo F_up 0 = topPS F_lo F_up 1 := by
    refine PowerSeries.ext fun n => ?_
    dsimp only [topPS, F_up]
    rw [evalPS7, evalPS7, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine congrArg (PowerSeries.coeff (R := MvPolynomial (Fin 11) K) n) ?_
    have hk : PowerSeries.coeff k (psRestrictF {1, 4, 5} f_up) =
        restrictF {1, 4, 5} (PowerSeries.coeff k f_up) := PowerSeries.coeff_mk _ _
    rw [hk]
    have hcomp : (aeval (upPS F_lo 0)).comp (restrictF (K := K) {1, 4, 5}) =
        (aeval (upPS F_lo 1)).comp (restrictF (K := K) {1, 4, 5}) := by
      apply MvPolynomial.algHom_ext; intro i
      fin_cases i <;> simp [restrictF, upPS, upIdx, upperLow]
    exact AlgHom.congr_fun hcomp (PowerSeries.coeff k f_up)
  -- Define the projection `π` keeping `{0, 1, 5, 6, 7}` (`x, x₁, x₁₂, x₁₃, x₁₄`) and killing the rest.
  let π : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval (fun i : Fin 11 => if i ∈ ({0, 1, 5, 6, 7} : Finset (Fin 11)) then X i else 0)
  let psπ : PS 11 K →ₐ[K] PS 11 K :=
    { toRingHom := PowerSeries.map π.toRingHom
      commutes' := fun c => by
        refine PowerSeries.ext fun n => ?_
        cases n with
        | zero => simp [Algebra.algebraMap_eq_smul_one]
        | succ m => simp [Algebra.algebraMap_eq_smul_one] }
  have hpsπ_coeff : ∀ (n : ℕ) (s : PS 11 K),
      PowerSeries.coeff n (psπ s) = π (PowerSeries.coeff n s) := fun n s =>
    PowerSeries.coeff_map π.toRingHom n s
  have hpsπ_evalPS7 : ∀ (f : PS 7 K) (u : Fin 7 → PS 11 K),
      psπ (evalPS7 f u) = evalPS7 f (fun i => psπ (u i)) := fun f u => by
    refine PowerSeries.ext fun n => ?_
    rw [hpsπ_coeff, evalPS7, evalPS7, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hpsπ_coeff]
    have hcomp : psπ.comp (aeval u) = aeval (fun i => psπ (u i)) := by
      apply MvPolynomial.algHom_ext; intro i; simp
    exact congrArg (PowerSeries.coeff (R := MvPolynomial (Fin 11) K) n)
      (AlgHom.congr_fun hcomp (PowerSeries.coeff k f))
  have hpsπ_X : ∀ j : Fin 11,
      psπ (PowerSeries.X * PowerSeries.C (X j : MvPolynomial (Fin 11) K)) =
        if j ∈ ({0, 1, 5, 6, 7} : Finset (Fin 11)) then
          PowerSeries.X * PowerSeries.C (X j : MvPolynomial (Fin 11) K)
        else 0 := fun j => by
    refine PowerSeries.ext fun n => ?_
    rw [hpsπ_coeff]
    by_cases hj : j ∈ ({0, 1, 5, 6, 7} : Finset (Fin 11))
    · simp only [hj, ite_true]
      cases n with
      | zero => simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
        split_ifs
        · simp only [π, aeval_X, hj, ite_true]
        · simp
    · simp only [hj, ite_false, map_zero]
      cases n with
      | zero => simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
        split_ifs
        · simp only [π, aeval_X, hj, ite_false]
        · simp
  -- Cube 3 (`234`) maps to `0` under `psπ`:
  have hlow3 : psπ (evalPS7 f_lo (lowPS 3)) = 0 := by
    rw [hpsπ_evalPS7]
    have hEq : evalPS7 f_lo (fun i => psπ (lowPS 3 i)) =
        evalPS7 (psRestrictF {0} f_lo) (lowPS 3) := by
      refine PowerSeries.ext fun n => ?_
      rw [evalPS7, evalPS7, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine congrArg (PowerSeries.coeff (R := MvPolynomial (Fin 11) K) n) ?_
      have hk : PowerSeries.coeff k (psRestrictF {0} f_lo) =
          restrictF {0} (PowerSeries.coeff k f_lo) := PowerSeries.coeff_mk _ _
      rw [hk]
      have hcomp : aeval (fun i => psπ (lowPS (K := K) 3 i)) =
          (aeval (lowPS (K := K) 3)).comp (restrictF (K := K) {0}) := by
        apply MvPolynomial.algHom_ext; intro i
        fin_cases i <;> simp [restrictF, lowPS, loIdx, hpsπ_X]
      exact AlgHom.congr_fun hcomp (PowerSeries.coeff k f_lo)
    rw [hEq, hres0]
    refine PowerSeries.ext fun n => ?_
    rw [evalPS7, PowerSeries.coeff_mk, map_zero]
    exact Finset.sum_eq_zero fun k _ => by simp
  -- Cubes `c ∈ {0, 1, 2}` map to `evalPS7 F_lo (lowPS c)`:
  have hlow012 : ∀ c : Fin 4, c ≠ 3 →
      psπ (evalPS7 f_lo (lowPS c)) = evalPS7 F_lo (lowPS c) := fun c hc => by
    rw [hpsπ_evalPS7]
    refine PowerSeries.ext fun n => ?_
    dsimp only [F_lo]
    rw [evalPS7, evalPS7, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine congrArg (PowerSeries.coeff (R := MvPolynomial (Fin 11) K) n) ?_
    have hk : PowerSeries.coeff k (psRestrictF {0, 1, 4, 5} f_lo) =
        restrictF {0, 1, 4, 5} (PowerSeries.coeff k f_lo) := PowerSeries.coeff_mk _ _
    rw [hk]
    have hcomp : aeval (fun i => psπ (lowPS (K := K) c i)) =
        (aeval (lowPS (K := K) c)).comp (restrictF (K := K) {0, 1, 4, 5}) := by
      apply MvPolynomial.algHom_ext; intro i
      fin_cases c
      · fin_cases i <;> simp [restrictF, lowPS, loIdx, hpsπ_X]
      · fin_cases i <;> simp [restrictF, lowPS, loIdx, hpsπ_X]
      · fin_cases i <;> simp [restrictF, lowPS, loIdx, hpsπ_X]
      · exact absurd rfl hc
    exact AlgHom.congr_fun hcomp (PowerSeries.coeff k f_lo)
  -- For `l ∈ {1, 2, 3}`, `psπ (topPS f_lo f_up l) = topPS F_lo F_up l`:
  have htop_pi : ∀ l : Fin 4, l ≠ 0 →
      psπ (topPS f_lo f_up l) = topPS F_lo F_up l := fun l hl => by
    dsimp only [topPS]
    rw [hpsπ_evalPS7]
    refine PowerSeries.ext fun n => ?_
    dsimp only [F_up]
    rw [evalPS7, evalPS7, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine congrArg (PowerSeries.coeff (R := MvPolynomial (Fin 11) K) n) ?_
    have hk : PowerSeries.coeff k (psRestrictF {1, 4, 5} f_up) =
        restrictF {1, 4, 5} (PowerSeries.coeff k f_up) := PowerSeries.coeff_mk _ _
    rw [hk]
    have hcomp : aeval (fun i => psπ (upPS f_lo l i)) =
        (aeval (upPS F_lo l)).comp (restrictF (K := K) {1, 4, 5}) := by
      apply MvPolynomial.algHom_ext; intro i
      fin_cases l
      · exact absurd rfl hl
      · fin_cases i <;> simp [restrictF, upPS, upIdx, upperLow, hpsπ_X, hlow012, hlow3]
      · fin_cases i <;> simp [restrictF, upPS, upIdx, upperLow, hpsπ_X, hlow012, hlow3]
      · fin_cases i <;> simp [restrictF, upPS, upIdx, upperLow, hpsπ_X, hlow012, hlow3]
    exact AlgHom.congr_fun hcomp (PowerSeries.coeff k f_up)
  -- Conclude `topPS F_lo F_up i = topPS F_lo F_up j` for all `i, j`:
  have htop_all : ∀ l : Fin 4, topPS F_lo F_up l = topPS F_lo F_up 1 := fun l => by
    fin_cases l
    · exact htop01
    · rfl
    · change topPS F_lo F_up 2 = topPS F_lo F_up 1
      rw [← htop_pi 2 (by decide), ← htop_pi 1 (by decide), hcons 2 1]
    · change topPS F_lo F_up 3 = topPS F_lo F_up 1
      rw [← htop_pi 3 (by decide), ← htop_pi 1 (by decide), hcons 3 1]
  intro i j
  rw [htop_all i, htop_all j]

/-! ## Proposition 91.2: Formal pair kernel at a face-p pair -/

set_option maxHeartbeats 600000 in
/-- **Proposition 91.2 (rigidity half)**: if `(Q, Q')` of degree `n ≥ 2` lies in the face-p
formal pair kernel with `restrictF {0, 1, 4, 5} Q = 0` and `restrictF {1, 4, 5} Q' = 0`,
then `Q = 0 ∧ Q' = 0`. -/
theorem facep_kernel_zero [CharZero K] {α β γ α' β' γ' : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hβ' : β' ≠ 0) (hγ' : γ' ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {Q Q' : MvPolynomial (Fin 7) K}
    (hQhom : Q.IsHomogeneous n)
    (hQres : restrictF {0, 1, 4, 5} Q = 0)
    (hQ'res : restrictF {1, 4, 5} Q' = 0)
    (hkern : ∀ i j : Fin 4,
      pairLinOp (C α * X 1 + C β * X 4 + C γ * X 5) (![0, α', 0, 0, β', γ', 0] : Fin 7 → K) Q Q' i =
      pairLinOp (C α * X 1 + C β * X 4 + C γ * X 5) (![0, α', 0, 0, β', γ', 0] : Fin 7 → K) Q Q' j) :
    Q = 0 ∧ Q' = 0 := by
  haveI : Infinite K := CharZero.infinite K
  set ℓ : MvPolynomial (Fin 7) K := C α * X 1 + C β * X 4 + C γ * X 5
  set h : Fin 7 → K := ![0, α', 0, 0, β', γ', 0]
  -- Unpack the three kernel equations `E₀ = E₁`, `E₂ = E₁`, `E₃ = E₂`:
  have hQ'_01 : aeval (upLin ℓ 0) Q' = aeval (upLin ℓ 1) Q' := by
    have h01 := hkern 0 1
    simp only [pairLinOp, upperLow, h, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val, map_zero, zero_mul, add_zero] at h01
    linear_combination h01
  have hE21 : aeval (upLin ℓ 2) Q' - aeval (upLin ℓ 1) Q' =
      C γ' * (aeval (fun i => X (loIdx 1 i)) Q - aeval (fun i => X (loIdx 2 i)) Q) := by
    have h21 := hkern 2 1
    simp only [pairLinOp, upperLow, h, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val, map_zero, zero_mul, add_zero] at h21
    linear_combination h21
  have hE32 : aeval (upLin ℓ 3) Q' - aeval (upLin ℓ 2) Q' =
      C β' * (aeval (fun i => X (loIdx 0 i)) Q - aeval (fun i => X (loIdx 1 i)) Q) := by
    have h32 := hkern 3 2
    simp only [pairLinOp, upperLow, h, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val, map_zero, zero_mul, add_zero] at h32
    linear_combination h32
  have hev_up : ∀ (l : Fin 4) (z : Fin 11 → K),
      eval z (aeval (upLin ℓ l) Q') = eval (fun i => eval z (upLin ℓ l i)) Q' := fun l z =>
    eval_aeval_subst _ _ _
  -- Step 1: From `hQ'_01` and `hQ'res`, `Q'` vanishes on `{Δ = 0}`, so `Q' = Δ * M'`.
  have hQ'_H : ∀ t : Fin 6 → K,
      eval (Fin.snoc t (α * t 0 + β * t 2 + γ * t 3)) Q' = 0 := by
    intro t
    let z : Fin 11 → K := ![0, 0, t 0, 0, 0, t 1, (t 4 - β * t 1) / γ, (t 5 - β * t 1) / γ, t 2, t 3, 0]
    let z0 : Fin 11 → K := ![0, 0, 0, 0, 0, t 1, (t 4 - β * t 1) / γ, (t 5 - β * t 1) / γ, 0, 0, 0]
    have hz : eval z (aeval (upLin ℓ 1) Q') = eval z (aeval (upLin ℓ 0) Q') :=
      (congrArg (MvPolynomial.eval z) hQ'_01).symm
    have hz0 : eval z0 (aeval (upLin ℓ 0) Q') = eval z0 (aeval (upLin ℓ 1) Q') :=
      congrArg (MvPolynomial.eval z0) hQ'_01
    have h0eq : eval z (aeval (upLin ℓ 0) Q') = eval z0 (aeval (upLin ℓ 0) Q') := by
      rw [hev_up, hev_up]; congr 2; funext i
      fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z, z0]
    have h1z : (fun i : Fin 7 => eval z (upLin ℓ 1 i)) =
        Fin.snoc t (α * t 0 + β * t 2 + γ * t 3) := by
      funext i; fin_cases i <;>
        simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z, Fin.snoc, mul_div_cancel₀ _ hγ] <;> rfl
    have h1z0 : (fun i : Fin 7 => eval z0 (upLin ℓ 1 i)) = ![0, t 1, 0, 0, t 4, t 5, 0] := by
      funext i; fin_cases i <;>
        simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z0, mul_div_cancel₀ _ hγ]
    have hres : eval ![0, t 1, 0, 0, t 4, t 5, 0] Q' = 0 := by
      have := congrArg (MvPolynomial.eval ![0, t 1, 0, 0, t 4, t 5, 0]) hQ'res
      rw [map_zero] at this; unfold restrictF at this; rw [eval_aeval_subst] at this
      have hpt : (fun i : Fin 7 => eval ![0, t 1, 0, 0, t 4, t 5, 0]
          (if i ∈ ({1, 4, 5} : Finset (Fin 7)) then (X i : MvPolynomial (Fin 7) K) else 0)) =
          ![0, t 1, 0, 0, t 4, t 5, 0] := by funext i; fin_cases i <;> simp
      rwa [hpt] at this
    rw [hev_up 1 z, h1z] at hz
    rw [hev_up 1 z0, h1z0, hres] at hz0
    rw [hz, h0eq, hz0]
  obtain ⟨M', hQ'_fac⟩ := dvd_of_eval_hyperplane α β γ Q' hQ'_H
  set Δ : MvPolynomial (Fin 7) K := X 6 - C α * X 0 - C β * X 2 - C γ * X 3
  have hΔ_ne : Δ ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 0, 0, 1]) h0
    simp [Δ] at this
  have hQ'_up1 : aeval (upLin ℓ 1) Q' = 0 := by
    rw [hQ'_fac, map_mul]
    have hΔ1 : aeval (upLin ℓ 1) Δ = 0 := by
      simp only [Δ, map_sub, map_mul, algHom_C, algebraMap_eq, aeval_X, upLin, linLow, ℓ,
        upIdx, upperLow, loIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, map_add]
      ring
    rw [hΔ1, zero_mul]
  rw [hQ'_up1, sub_zero, hQ'_fac, map_mul] at hE21
  -- Evaluate `(ii)` at any `z : Fin 11 → K`:
  have hii : ∀ z : Fin 11 → K,
      ((α * z 2 + γ * z 9) - (α * z 3 + γ * z 10)) *
        eval ![z 3, z 6, z 8, z 10, α * z 1 + β * z 5 + γ * z 6,
               α * z 1 + β * z 6 + γ * z 7, α * z 2 + β * z 8 + γ * z 9] M' =
      γ' * (eval ![z 0, z 1, z 2, z 4, z 5, z 7, z 9] Q -
            eval ![z 0, z 1, z 3, z 4, z 6, z 7, z 10] Q) := fun z => by
    have h := congrArg (MvPolynomial.eval z) hE21
    rw [map_mul, map_mul, eval_C, eval_aeval_subst, eval_aeval_subst,
      show eval z (aeval (fun i => X (loIdx 1 i)) Q - aeval (fun i => X (loIdx 2 i)) Q) =
        eval z (aeval (fun i => X (loIdx 1 i)) Q) - eval z (aeval (fun i => X (loIdx 2 i)) Q) from map_sub _ _ _,
      eval_aeval_subst, eval_aeval_subst] at h
    have hΔ2 : eval (fun i => eval z (upLin ℓ 2 i)) Δ =
        (α * z 2 + γ * z 9) - (α * z 3 + γ * z 10) := by
      simp [Δ, upLin, linLow, ℓ, upIdx, upperLow, loIdx]; ring
    have hu2 : (fun i : Fin 7 => eval z (upLin ℓ 2 i)) =
        ![z 3, z 6, z 8, z 10, α * z 1 + β * z 5 + γ * z 6,
          α * z 1 + β * z 6 + γ * z 7, α * z 2 + β * z 8 + γ * z 9] := by
      funext i; fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx]
    have hl1 : (fun i : Fin 7 => eval z (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) =
        ![z 0, z 1, z 2, z 4, z 5, z 7, z 9] := by funext i; fin_cases i <;> simp [loIdx]
    have hl2 : (fun i : Fin 7 => eval z (X (loIdx 2 i) : MvPolynomial (Fin 11) K)) =
        ![z 0, z 1, z 3, z 4, z 6, z 7, z 10] := by funext i; fin_cases i <;> simp [loIdx]
    rwa [hΔ2, hu2, hl1, hl2] at h
  -- Step 2.1: `M'` depends on `(X₂, X₆)` only through `X₆ - β X₂`:
  have hM'_Z : ∀ t : Fin 7 → K,
      eval t M' = eval ![t 0, t 1, 0, t 3, t 4, t 5, t 6 - β * t 2] M' := by
    have hpoly : Δ * (M' - aeval ![X 0, X 1, 0, X 3, X 4, X 5, X 6 - C β * X 2] M') = 0 := by
      refine MvPolynomial.funext fun t => ?_
      rw [map_zero, map_mul]
      rw [show eval t (M' - aeval ![X 0, X 1, 0, X 3, X 4, X 5, X 6 - C β * X 2] M') =
        eval t M' - eval t (aeval ![X 0, X 1, 0, X 3, X 4, X 5, X 6 - C β * X 2] M') from map_sub _ _ _,
        eval_aeval_subst]
      have harg : (fun i : Fin 7 => eval t (![X 0, X 1, 0, X 3, X 4, X 5, X 6 - C β * X 2] i)) =
          ![t 0, t 1, 0, t 3, t 4, t 5, t 6 - β * t 2] := by funext i; fin_cases i <;> simp
      rw [harg]
      have h1 := hii ![0, 0, (t 6 - β * t 2) / α, t 0, 0, (t 4 - γ * t 1) / β, t 1,
        (t 5 - β * t 1) / γ, t 2, 0, t 3]
      have h2 := hii ![0, 0, (t 6 - β * t 2) / α, t 0, 0, (t 4 - γ * t 1) / β, t 1,
        (t 5 - β * t 1) / γ, 0, 0, t 3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.cons_val, mul_zero, add_zero, zero_add,
        mul_div_cancel₀ _ hα, mul_div_cancel₀ _ hβ, mul_div_cancel₀ _ hγ,
        sub_add_cancel, add_sub_cancel] at h1 h2
      have hΔt : eval t Δ = t 6 - β * t 2 - (α * t 0 + γ * t 3) := by simp [Δ]; ring
      rw [hΔt]
      rw [show ![t 0, t 1, t 2, t 3, t 4, t 5, t 6] = t from by funext i; fin_cases i <;> rfl] at h1
      linear_combination h1 - h2
    have hsub := (mul_eq_zero.mp hpoly).resolve_left hΔ_ne
    intro t
    have h := congrArg (MvPolynomial.eval t) hsub
    rw [map_zero, map_sub, eval_aeval_subst, sub_eq_zero] at h
    have harg : (fun i : Fin 7 => eval t (![X 0, X 1, 0, X 3, X 4, X 5, X 6 - C β * X 2] i)) =
        ![t 0, t 1, 0, t 3, t 4, t 5, t 6 - β * t 2] := by funext i; fin_cases i <;> simp
    rwa [harg] at h
  -- Step 2.2: `Q` depends on `(X₂, X₆)` only through `α X₂ + γ X₆`:
  have hQ_W : ∀ t : Fin 7 → K,
      eval t Q = eval ![t 0, t 1, (α * t 2 + γ * t 6) / α, t 3, t 4, t 5, 0] Q := by
    intro t
    have h1 := hii ![t 0, t 1, t 2, 0, t 3, t 4, 0, t 5, 0, t 6, 0]
    have h2 := hii ![t 0, t 1, (α * t 2 + γ * t 6) / α, 0, t 3, t 4, 0, t 5, 0, 0, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, mul_zero, add_zero, mul_div_cancel₀ _ hα] at h1 h2
    have hdiff : γ' * (eval ![t 0, t 1, t 2, t 3, t 4, t 5, t 6] Q -
        eval ![t 0, t 1, (α * t 2 + γ * t 6) / α, t 3, t 4, t 5, 0] Q) = 0 := by
      linear_combination h2 - h1
    have hsub := (mul_eq_zero.mp hdiff).resolve_left hγ'
    rw [show ![t 0, t 1, t 2, t 3, t 4, t 5, t 6] = t from by funext i; fin_cases i <;> rfl] at hsub
    exact sub_eq_zero.mp hsub
  -- Step 2.3: `M'` depends on `(X₀, X₃)` only through `α X₀ + γ X₃`:
  have hM'_U : ∀ t : Fin 7 → K,
      eval t M' = eval ![(α * t 0 + γ * t 3) / α, t 1, 0, 0, t 4, t 5, t 6 - β * t 2] M' := by
    have hpoly : Δ * (M' - aeval ![C α⁻¹ * (C α * X 0 + C γ * X 3), X 1, 0, 0, X 4, X 5, X 6 - C β * X 2] M') = 0 := by
      refine MvPolynomial.funext fun t => ?_
      rw [map_zero, map_mul]
      rw [show eval t (M' - aeval ![C α⁻¹ * (C α * X 0 + C γ * X 3), X 1, 0, 0, X 4, X 5, X 6 - C β * X 2] M') =
        eval t M' - eval t (aeval ![C α⁻¹ * (C α * X 0 + C γ * X 3), X 1, 0, 0, X 4, X 5, X 6 - C β * X 2] M') from map_sub _ _ _,
        eval_aeval_subst]
      have harg : (fun i : Fin 7 => eval t (![C α⁻¹ * (C α * X 0 + C γ * X 3), X 1, 0, 0, X 4, X 5, X 6 - C β * X 2] i)) =
          ![(α * t 0 + γ * t 3) / α, t 1, 0, 0, t 4, t 5, t 6 - β * t 2] := by
        funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
      rw [harg, hM'_Z t]
      have h1 := hii ![0, 0, (t 6 - β * t 2) / α, t 0, 0, (t 4 - γ * t 1) / β, t 1,
        (t 5 - β * t 1) / γ, 0, 0, t 3]
      have h2 := hii ![0, 0, (t 6 - β * t 2) / α, (α * t 0 + γ * t 3) / α, 0, (t 4 - γ * t 1) / β, t 1,
        (t 5 - β * t 1) / γ, 0, 0, 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.cons_val, mul_zero, add_zero, zero_add,
        mul_div_cancel₀ _ hα, mul_div_cancel₀ _ hβ, mul_div_cancel₀ _ hγ,
        sub_add_cancel, add_sub_cancel] at h1 h2
      have hqeq : eval ![0, 0, t 0, 0, t 1, (t 5 - β * t 1) / γ, t 3] Q =
          eval ![0, 0, (α * t 0 + γ * t 3) / α, 0, t 1, (t 5 - β * t 1) / γ, 0] Q := by
        have := hQ_W ![0, 0, t 0, 0, t 1, (t 5 - β * t 1) / γ, t 3]
        simpa using this
      rw [hqeq] at h1
      have hΔt : eval t Δ = t 6 - β * t 2 - (α * t 0 + γ * t 3) := by simp [Δ]; ring
      rw [hΔt]
      linear_combination h1 - h2
    have hsub := (mul_eq_zero.mp hpoly).resolve_left hΔ_ne
    intro t
    have h := congrArg (MvPolynomial.eval t) hsub
    rw [map_zero, map_sub, eval_aeval_subst, sub_eq_zero] at h
    have harg : (fun i : Fin 7 => eval t (![C α⁻¹ * (C α * X 0 + C γ * X 3), X 1, 0, 0, X 4, X 5, X 6 - C β * X 2] i)) =
        ![(α * t 0 + γ * t 3) / α, t 1, 0, 0, t 4, t 5, t 6 - β * t 2] := by
      funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
    rwa [harg] at h
  -- Step 2.4: Split `Q(t) = k(t 0, t 1, t 3, t 5) + n'(t 1, t 4, t 5, α t 2 + γ t 6)`
  -- where `k(x, x₁, x₄, x₁₄) = Q(x, x₁, 0, x₄, 0, x₁₄, 0)` and `n'(x₁, x₁₂, x₁₄, w) = Q(0, x₁, w/α, 0, x₁₂, x₁₄, 0)`.
  have hQ_res_eval : ∀ x₀ x₁ x₄ x₅ : K, eval ![x₀, x₁, 0, 0, x₄, x₅, 0] Q = 0 := fun x₀ x₁ x₄ x₅ => by
    have := congrArg (MvPolynomial.eval ![x₀, x₁, 0, 0, x₄, x₅, 0]) hQres
    rw [map_zero] at this; unfold restrictF at this; rw [eval_aeval_subst] at this
    have hpt : (fun i : Fin 7 => eval ![x₀, x₁, 0, 0, x₄, x₅, 0]
        (if i ∈ ({0, 1, 4, 5} : Finset (Fin 7)) then (X i : MvPolynomial (Fin 7) K) else 0)) =
        ![x₀, x₁, 0, 0, x₄, x₅, 0] := by funext i; fin_cases i <;> simp
    rwa [hpt] at this
  have hQ_split : ∀ t : Fin 7 → K,
      eval t Q = eval ![t 0, t 1, 0, t 3, 0, t 5, 0] Q +
        eval ![0, t 1, (α * t 2 + γ * t 6) / α, 0, t 4, t 5, 0] Q := by
    intro t
    have h1 := hii ![t 0, t 1, t 2, 0, t 3, t 4, 0, t 5, 0, t 6, 0]
    have h2 := hii ![0, t 1, t 2, 0, 0, t 4, 0, t 5, 0, t 6, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, mul_zero, add_zero] at h1 h2
    have hdiff : γ' * ((eval ![t 0, t 1, t 2, t 3, t 4, t 5, t 6] Q -
        eval ![t 0, t 1, 0, t 3, 0, t 5, 0] Q) -
        (eval ![0, t 1, t 2, 0, t 4, t 5, t 6] Q - eval ![0, t 1, 0, 0, 0, t 5, 0] Q)) = 0 := by
      linear_combination h2 - h1
    have hsub := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hγ')
    rw [show ![t 0, t 1, t 2, t 3, t 4, t 5, t 6] = t from by funext i; fin_cases i <;> rfl,
      hQ_res_eval 0 (t 1) 0 (t 5), sub_zero] at hsub
    have hW := hQ_W ![0, t 1, t 2, 0, t 4, t 5, t 6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val] at hW
    rw [hW] at hsub
    linear_combination hsub
  -- Step 2.5: `n'` is free of `X₄`, and depends on `(X₁, X₅)` only through `V = α X₁ + γ X₅`:
  have hn'_free4 : ∀ x₁ x₁₂ x₁₄ w : K,
      eval ![0, x₁, w / α, 0, x₁₂, x₁₄, 0] Q = eval ![0, x₁, w / α, 0, 0, x₁₄, 0] Q := by
    intro x₁ x₁₂ x₁₄ w
    have h := hii ![0, x₁, w / α, w / α, 0, x₁₂, 0, x₁₄, 0, 0, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, mul_zero, add_zero, sub_self, zero_mul] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hγ')
  -- Now `(ii)` with `k` canceled and `n'` free of `X₄`:
  have hii_n' : ∀ x₁ x₁₂ x₁₃ x₁₄ w w' : K,
      (w - w') * eval ![w' / α, x₁₃, 0, 0, α * x₁ + β * x₁₂ + γ * x₁₃, α * x₁ + β * x₁₃ + γ * x₁₄, w] M' =
      γ' * (eval ![0, x₁, w / α, 0, 0, x₁₄, 0] Q - eval ![0, x₁, w' / α, 0, 0, x₁₄, 0] Q) := by
    intro x₁ x₁₂ x₁₃ x₁₄ w w'
    have h := hii ![0, x₁, w / α, w' / α, 0, x₁₂, x₁₃, x₁₄, 0, 0, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, mul_zero, add_zero, mul_div_cancel₀ _ hα] at h
    rw [hQ_split ![0, x₁, w / α, 0, x₁₂, x₁₄, 0], hQ_split ![0, x₁, w' / α, 0, x₁₃, x₁₄, 0]] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, mul_zero, add_zero, mul_div_cancel₀ _ hα,
      hQ_res_eval, zero_add] at h
    rwa [hn'_free4 x₁ x₁₂ x₁₄ w, hn'_free4 x₁ x₁₃ x₁₄ w'] at h
  -- Define `ν(V, W) := Q(0, V / α, W / α, 0, 0, 0, 0)` (homogeneous of degree `n`!):
  obtain ⟨ν, hν_eval, hν_hom⟩ : ∃ ν : MvPolynomial (Fin 2) K,
      (∀ V W : K, eval ![V, W] ν = eval ![0, V / α, W / α, 0, 0, 0, 0] Q) ∧
      ν.IsHomogeneous n := by
    refine ⟨aeval ![0, C α⁻¹ * X 0, C α⁻¹ * X 1, 0, 0, 0, 0] Q, fun V W => ?_, ?_⟩
    · rw [eval_aeval_subst]; congr 2; funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
    · rw [Q.as_sum, map_sum]
      refine IsHomogeneous.sum _ _ _ fun d hd => ?_
      have hdeg := hQhom (mem_support_iff.mp hd)
      rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_seven]
      simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
      by_cases hz : (0 : MvPolynomial (Fin 2) K) ^ d 0 * 0 ^ d 3 * 0 ^ d 4 * 0 ^ d 5 * 0 ^ d 6 = 0
      · convert isHomogeneous_zero (Fin 2) K n; linear_combination
          C (Q.coeff d) * (C α⁻¹ * X 0) ^ d 1 * (C α⁻¹ * X 1) ^ d 2 * hz
      · have hd0 : d 0 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
        have hd3 : d 3 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
        have hd4 : d 4 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
        have hd5 : d 5 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
        have hd6 : d 6 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
        have hsum : d 1 + d 2 = n := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_seven] at hdeg
          simp [hd0, hd3, hd4, hd5, hd6] at hdeg
          exact hdeg
        have h1 : C (Q.coeff d) * ((0 ^ d 0 * (C α⁻¹ * X 0) ^ d 1 * (C α⁻¹ * X 1) ^ d 2 *
            0 ^ d 3 * 0 ^ d 4 * 0 ^ d 5 * 0 ^ d 6 : MvPolynomial (Fin 2) K)) =
            C (Q.coeff d * α⁻¹ ^ d 1 * α⁻¹ ^ d 2) * (X 0 ^ d 1 * X 1 ^ d 2) := by
          simp only [hd0, hd3, hd4, hd5, hd6, pow_zero, mul_one, one_mul, mul_pow, map_mul, map_pow]
          ring
        convert (isHomogeneous_C (Fin 2) (Q.coeff d * α⁻¹ ^ d 1 * α⁻¹ ^ d 2)).mul
          ((show ((X 0 : MvPolynomial (Fin 2) K) ^ d 1).IsHomogeneous (d 1) by
            simpa using (isHomogeneous_X K (0 : Fin 2)).pow (d 1)).mul
           (show ((X 1 : MvPolynomial (Fin 2) K) ^ d 2).IsHomogeneous (d 2) by
            simpa using (isHomogeneous_X K (1 : Fin 2)).pow (d 2))) using 1
        omega
  -- Show `Q'(t) = γ' * (ν(t 5 - β t 1, t 6 - β t 2) - ν(t 5 - β t 1, α t 0 + γ t 3))`:
  have hQ'_ν : ∀ t : Fin 7 → K,
      eval t Q' = γ' * (eval ![t 5 - β * t 1, t 6 - β * t 2] ν -
                        eval ![t 5 - β * t 1, α * t 0 + γ * t 3] ν) := by
    intro t
    rw [hQ'_fac, map_mul, hM'_U t]
    have hΔt : eval t Δ = (t 6 - β * t 2) - (α * t 0 + γ * t 3) := by simp [Δ]; ring
    rw [hΔt]
    have h := hii_n' ((t 5 - β * t 1) / α) ((t 4 - (t 5 - β * t 1) - γ * t 1) / β) (t 1) 0
      (t 6 - β * t 2) (α * t 0 + γ * t 3)
    simp only [mul_zero, add_zero, mul_div_cancel₀ _ hα, mul_div_cancel₀ _ hβ] at h
    rw [show t 5 - β * t 1 + (t 4 - (t 5 - β * t 1) - γ * t 1) + γ * t 1 = t 4 by ring,
      show t 5 - β * t 1 + β * t 1 = t 5 by ring] at h
    rw [h, hν_eval, hν_eval]
  -- Step 3: Use `(iii)` (`hE32`) to kill `ν` (and hence `Q'`) and then `k` (and hence `Q`)!
  -- First, `hE32` gives `β' * (Q(lo 0) - Q(lo 1)) = Q'(up 3) - Q'(up 2)`!
  -- Differentiate both sides in `z 10` (`x₃₄`)!
  have hQ'_poly : Q' = C γ' * (aeval ![X 5 - C β * X 1, X 6 - C β * X 2] ν -
      aeval ![X 5 - C β * X 1, C α * X 0 + C γ * X 3] ν) := by
    refine MvPolynomial.funext fun t => ?_
    rw [map_mul, eval_C, map_sub, eval_aeval_subst, eval_aeval_subst]
    have h1 : (fun i : Fin 2 => eval t (![X 5 - C β * X 1, X 6 - C β * X 2] i)) =
        ![t 5 - β * t 1, t 6 - β * t 2] := by funext i; fin_cases i <;> simp
    have h2 : (fun i : Fin 2 => eval t (![X 5 - C β * X 1, C α * X 0 + C γ * X 3] i)) =
        ![t 5 - β * t 1, α * t 0 + γ * t 3] := by funext i; fin_cases i <;> simp
    rw [h1, h2, hQ'_ν t]
  have hν_zero : ν = 0 := by
    -- In `hE32`, `loIdx 0 = ![0, 1, 2, 3, 5, 6, 8]` and `loIdx 1 = ![0, 1, 2, 4, 5, 7, 9]` — neither uses `10`!
    -- Apply `pderiv 10` to `hE32`:
    have hp10 := congrArg (pderiv (10 : Fin 11)) hE32
    have hrhs0 : pderiv (10 : Fin 11) (C β' * (aeval (fun i => X (loIdx 0 i)) Q -
        aeval (fun i => X (loIdx 1 i)) Q)) = 0 := by
      rw [pderiv_C_mul, map_sub,
        pderiv_aeval_zero_face 10 _ (fun i => by fin_cases i <;> simp [loIdx, pderiv_X_of_ne]) Q,
        pderiv_aeval_zero_face 10 _ (fun i => by fin_cases i <;> simp [loIdx, pderiv_X_of_ne]) Q,
        sub_self, mul_zero]
    rw [hrhs0, map_sub] at hp10
    -- Compute `aeval (upLin ℓ 3) Q'` and `aeval (upLin ℓ 2) Q'` via `hQ'_poly`:
    have hup3_Q' : aeval (upLin ℓ 3) Q' =
        C γ' * (aeval ![C α * X 1 + C β * X 6 + C (γ - β) * X 7, C α * X 2 + C (γ - β) * X 9 + C β * X 8] ν -
                aeval ![C α * X 1 + C β * X 6 + C (γ - β) * X 7, C α * X 4 + C γ * X 10] ν) := by
      refine MvPolynomial.funext fun z => ?_
      rw [hQ'_poly, map_mul, algHom_C, algebraMap_eq, map_sub, eval_mul, eval_C, eval_sub,
        eval_mul, eval_C, eval_sub, eval_aeval_subst, eval_aeval_subst, eval_aeval_subst,
        eval_aeval_subst, eval_aeval_subst, eval_aeval_subst]
      congr 1; congr 1 <;>
        (congr 2; funext i; fin_cases i <;>
          (simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx]; try ring))
    have hup2_Q' : aeval (upLin ℓ 2) Q' =
        C γ' * (aeval ![C α * X 1 + C γ * X 7, C α * X 2 + C γ * X 9] ν -
                aeval ![C α * X 1 + C γ * X 7, C α * X 3 + C γ * X 10] ν) := by
      refine MvPolynomial.funext fun z => ?_
      rw [hQ'_poly, map_mul, algHom_C, algebraMap_eq, map_sub, eval_mul, eval_C, eval_sub,
        eval_mul, eval_C, eval_sub, eval_aeval_subst, eval_aeval_subst, eval_aeval_subst,
        eval_aeval_subst, eval_aeval_subst, eval_aeval_subst]
      congr 1; congr 1 <;>
        (congr 2; funext i; fin_cases i <;>
          (simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx]; try ring))
    have hp10_3 : pderiv (10 : Fin 11) (aeval (upLin ℓ 3) Q') =
        C γ' * -(C γ * aeval ![C α * X 1 + C β * X 6 + C (γ - β) * X 7, C α * X 4 + C γ * X 10] (pderiv 1 ν)) := by
      rw [hup3_Q', pderiv_C_mul, map_sub]
      rw [pderiv_aeval_zero_face 10 _ (fun i => by fin_cases i <;> simp [pderiv_C_mul, pderiv_X_of_ne]) ν,
        pderiv_aeval_chain_fin2 10 γ _ (by simp [pderiv_C_mul, pderiv_X_of_ne]) (by simp [pderiv_C_mul, pderiv_X_of_ne]) ν,
        zero_sub]
    have hp10_2 : pderiv (10 : Fin 11) (aeval (upLin ℓ 2) Q') =
        C γ' * -(C γ * aeval ![C α * X 1 + C γ * X 7, C α * X 3 + C γ * X 10] (pderiv 1 ν)) := by
      rw [hup2_Q', pderiv_C_mul, map_sub]
      rw [pderiv_aeval_zero_face 10 _ (fun i => by fin_cases i <;> simp [pderiv_C_mul, pderiv_X_of_ne]) ν,
        pderiv_aeval_chain_fin2 10 γ _ (by simp [pderiv_C_mul, pderiv_X_of_ne]) (by simp [pderiv_C_mul, pderiv_X_of_ne]) ν,
        zero_sub]
    rw [hp10_3, hp10_2] at hp10
    -- Therefore `∂₁ν(V₄, U₄) = ∂₁ν(V₃, U₃)` for all 4 independent values!
    have hd1_const : ∀ V U : K, eval ![V, U] (pderiv 1 ν) = eval ![0, 0] (pderiv 1 ν) := by
      intro V U
      have h := congrArg (MvPolynomial.eval ![0, 0, 0, 0, U / α, 0, V / β, 0, 0, 0, 0]) hp10
      rw [map_zero, map_sub, map_mul, map_mul, map_neg, map_neg, map_mul, map_mul,
        eval_C, eval_C, eval_aeval_subst, eval_aeval_subst] at h
      have h1 : (fun i : Fin 2 => eval ![0, 0, 0, 0, U / α, 0, V / β, 0, 0, 0, 0]
          (![C α * X 1 + C β * X 6 + C (γ - β) * X 7, C α * X 4 + C γ * X 10] i)) = ![V, U] := by
        funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hα, mul_div_cancel₀ _ hβ]
      have h2 : (fun i : Fin 2 => eval ![0, 0, 0, 0, U / α, 0, V / β, 0, 0, 0, 0]
          (![C α * X 1 + C γ * X 7, C α * X 3 + C γ * X 10] i)) = ![0, 0] := by
        funext i; fin_cases i <;> simp
      rw [h1, h2] at h
      have hmul : γ' * γ * (eval ![0, 0] (pderiv 1 ν) - eval ![V, U] (pderiv 1 ν)) = 0 := by
        linear_combination h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hγ' hγ))).symm
    -- `pderiv 1 ν` is homogeneous of degree `n - 1 ≥ 1` and constant, hence `0`!
    have hd1_zero : pderiv 1 ν = 0 := by
      have hc0 : eval ![0, 0] (pderiv 1 ν) = 0 := by
        have hhom1 : (pderiv 1 ν).IsHomogeneous (n - 1) := isHomogeneous_pderiv hν_hom 1
        have := isHomogeneous_eval_zero hhom1 (by omega)
        simpa [show (![0, 0] : Fin 2 → K) = 0 from by funext i; fin_cases i <;> rfl] using this
      refine MvPolynomial.funext fun y => ?_
      rw [map_zero, show y = ![y 0, y 1] from by funext i; fin_cases i <;> rfl, hd1_const, hc0]
    -- Since `pderiv 1 ν = 0`, `ν` is free of `X 1`, so `ν(V, W) = ν(V, 0) = 0`!
    have h1not := notMem_vars_of_pderiv_eq_zero hd1_zero
    refine MvPolynomial.funext fun y => ?_
    rw [map_zero, ← O2ConjSInfra.eval_update_of_notMem_vars h1not y 0]
    have hu : update y 1 0 = ![y 0, 0] := by funext i; fin_cases i <;> simp [update]
    rw [hu, hν_eval, zero_div, hQ_res_eval]
  -- Now `Q' = 0`:
  have hQ'_zero : Q' = 0 := by
    rw [hQ'_poly, hν_zero, map_zero, map_zero, sub_self, mul_zero]
  -- And `n' = 0`, so `Q(t) = k(t 0, t 1, t 3, t 5)`; from `hE32`, `k(x, x₁, x₃, x₁₃) = k(x, x₁, x₄, x₁₄)`:
  have hQ_zero : Q = 0 := by
    have hn'0 : ∀ x₁ x₁₂ x₁₄ w : K, eval ![0, x₁, w / α, 0, x₁₂, x₁₄, 0] Q = 0 := by
      intro x₁ x₁₂ x₁₄ w
      rw [hn'_free4]
      have h := hii_n' x₁ 0 0 x₁₄ w 0
      have hM0 : M' = 0 := by
        rw [hQ'_zero] at hQ'_fac
        exact (mul_eq_zero.mp hQ'_fac.symm).resolve_left hΔ_ne
      rw [hM0, map_zero, mul_zero, zero_div, hQ_res_eval, sub_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hγ'
    have hQk : ∀ t : Fin 7 → K, eval t Q = eval ![t 0, t 1, 0, t 3, 0, t 5, 0] Q := fun t => by
      rw [hQ_split t, hn'0, add_zero]
    rw [hQ'_zero, map_zero, map_zero, sub_self] at hE32
    have hk_eq : ∀ x₀ x₁ x₃ x₅ : K,
        eval ![x₀, x₁, 0, x₃, 0, x₅, 0] Q = eval ![x₀, x₁, 0, 0, 0, 0, 0] Q := by
      intro x₀ x₁ x₃ x₅
      have h := congrArg (MvPolynomial.eval ![x₀, x₁, 0, x₃, 0, 0, x₅, 0, 0, 0, 0]) hE32
      rw [map_zero, map_mul, eval_C, map_sub, eval_aeval_subst, eval_aeval_subst] at h
      have hl0 : (fun i : Fin 7 => eval ![x₀, x₁, 0, x₃, 0, 0, x₅, 0, 0, 0, 0]
          (X (loIdx 0 i) : MvPolynomial (Fin 11) K)) = ![x₀, x₁, 0, x₃, 0, x₅, 0] := by
        funext i; fin_cases i <;> simp [loIdx]
      have hl1 : (fun i : Fin 7 => eval ![x₀, x₁, 0, x₃, 0, 0, x₅, 0, 0, 0, 0]
          (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) = ![x₀, x₁, 0, 0, 0, 0, 0] := by
        funext i; fin_cases i <;> simp [loIdx]
      rw [hl0, hl1] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hβ')
    refine MvPolynomial.funext fun t => ?_
    rw [map_zero, hQk t, hk_eq, hQ_res_eval]
  exact ⟨hQ_zero, hQ'_zero⟩

/-! ## Theorem 91.3: Exclusion of Face-p and Face-r -/

/-- Face-p (`IsFaceP`) is impossible for an irreducible full-support split rule. -/
theorem not_facep [IsAlgClosed K] [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (hvars : R.vars = Finset.univ)
    (hGA : GenericAgree (evalP R)) (hsp : SplitLevel R) (D : SplitDatum R)
    (hfp : IsFaceP R D) : False := by
  haveI : Infinite K := CharZero.infinite K
  obtain ⟨hlo1, hlo4, hlo5, hlo2, hlo3, hlo6, hup1, hup4, hup5, hup2, hup3, hup6⟩ := hfp
  obtain ⟨a₀, a₁, a₂, hγv, hPv, hPupv, _, ha3, ha4, hpj, hloIff, hupIff⟩ :=
    exists_generic_levelDatum hR hGA D 1 (by simp) one_ne_zero
  set a₃ := -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ
  set a₄ := -eval ![a₁, a₂, a₃, 0] (levelConst R) / eval ![a₁, a₂, a₃, 0] (levelPivot R)
  have hloS : slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
  have hupS : slope (evalP R) (loPt a₁ a₂ a₃ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
  set Plo := trAt (loPt a₀ a₁ a₂ a₃) R
  set Pup := trAt (loPt a₁ a₂ a₃ a₄) R
  have hcons : FormalPairCons (solvedPS Plo) (solvedPS Pup) :=
    formalPairCons_of_levelDatum hR hGA hloS ha3 hupS ha4
  have hPlo0 : eval 0 Plo = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0
    rw [eval_zero_trAt hR, ha3]; exact eval_loPt_solve hR hloS
  have hPup0 : eval 0 Pup = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0
    rw [eval_zero_trAt hR, ha4]; exact eval_loPt_solve hR hupS
  have hPloA : eval 0 (pderiv 7 Plo) ≠ 0 := eval_pderiv7_trAt_loPt hR hPv
  have hPupA : eval 0 (pderiv 7 Pup) ≠ 0 := eval_pderiv7_trAt_loPt hR hPupv
  have hres0 : psRestrictF {0} (solvedPS Plo) = 0 :=
    restrictF_zero_solvedPS_eq_zero hR D hγv rfl hPv
  have hcons_F : FormalPairCons (psRestrictF {0, 1, 4, 5} (solvedPS Plo))
      (psRestrictF {1, 4, 5} (solvedPS Pup)) :=
    formalPairCons_facep_restrict hcons hres0
  -- First-order coefficients:
  set α := -eval 0 (pderiv (1 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  set β := -eval 0 (pderiv (4 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  set γ := -eval 0 (pderiv (5 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  set α' := -eval 0 (pderiv (1 : Fin 7).castSucc Pup) / eval 0 (pderiv 7 Pup)
  set β' := -eval 0 (pderiv (4 : Fin 7).castSucc Pup) / eval 0 (pderiv 7 Pup)
  set γ' := -eval 0 (pderiv (5 : Fin 7).castSucc Pup) / eval 0 (pderiv 7 Pup)
  have hα : α ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hloIff 1).mp hlo1)) hPloA
  have hβ : β ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hloIff 4).mp hlo4)) hPloA
  have hγ : γ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hloIff 5).mp hlo5)) hPloA
  have hβ' : β' ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hupIff 4).mp hup4)) hPupA
  have hγ' : γ' ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hupIff 5).mp hup5)) hPupA
  have hlo0 : eval 0 (pderiv (0 : Fin 7).castSucc Plo) = 0 :=
    (hloIff 0).mpr (gLoPoly_zero_eq_zero hR hsp D.hγδ D.hPne)
  have hup0 : eval 0 (pderiv (0 : Fin 7).castSucc Pup) = 0 := by
    have h1 : eval 0 (pderiv 7 Plo) * eval 0 (pderiv (0 : Fin 7).castSucc Pup) =
        eval 0 (pderiv (1 : Fin 7).castSucc Plo) * eval 0 (pderiv (6 : Fin 7).castSucc Pup) := hpj.1
    have h6 : eval 0 (pderiv (6 : Fin 7).castSucc Pup) = 0 := (hupIff 6).mpr hup6
    rw [h6, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hPloA
  have hlo_c1 : PowerSeries.coeff 1 (solvedPS Plo) = C α * X 1 + C β * X 4 + C γ * X 5 := by
    rw [coeff_one_solvedPS hPlo0 hPloA, Fin.sum_univ_seven]
    have h0 : constantCoeff (pderiv (0 : Fin 8) Plo) = 0 := by rw [← eval_zero]; exact hlo0
    have h2 : constantCoeff (pderiv (2 : Fin 8) Plo) = 0 := by rw [← eval_zero]; exact (hloIff 2).mpr hlo2
    have h3 : constantCoeff (pderiv (3 : Fin 8) Plo) = 0 := by rw [← eval_zero]; exact (hloIff 3).mpr hlo3
    have h6 : constantCoeff (pderiv (6 : Fin 8) Plo) = 0 := by rw [← eval_zero]; exact (hloIff 6).mpr hlo6
    simp [α, β, γ, h0, h2, h3, h6]
  have hup_c1 : PowerSeries.coeff 1 (solvedPS Pup) =
      ∑ v : Fin 7, C ((![0, α', 0, 0, β', γ', 0] : Fin 7 → K) v) * X v := by
    rw [coeff_one_solvedPS hPup0 hPupA]
    have h0 : constantCoeff (pderiv (0 : Fin 8) Pup) = 0 := by rw [← eval_zero]; exact hup0
    have h2 : constantCoeff (pderiv (2 : Fin 8) Pup) = 0 := by rw [← eval_zero]; exact (hupIff 2).mpr hup2
    have h3 : constantCoeff (pderiv (3 : Fin 8) Pup) = 0 := by rw [← eval_zero]; exact (hupIff 3).mpr hup3
    have h6 : constantCoeff (pderiv (6 : Fin 8) Pup) = 0 := by rw [← eval_zero]; exact (hupIff 6).mpr hup6
    refine Finset.sum_congr rfl fun v _ => ?_
    fin_cases v <;> simp [α', β', γ', h0, h2, h3, h6]
  -- Strong induction on `n`: `(solvedPS Plo, solvedPS Pup) = (F_lo, F_up)`!
  have hrig : ∀ n : ℕ,
      PowerSeries.coeff n (solvedPS Plo) = PowerSeries.coeff n (psRestrictF {0, 1, 4, 5} (solvedPS Plo)) ∧
      PowerSeries.coeff n (solvedPS Pup) = PowerSeries.coeff n (psRestrictF {1, 4, 5} (solvedPS Pup)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n 2 with hlt | hn2
      · interval_cases n
        · constructor <;> simp [PowerSeries.coeff_zero_eq_constantCoeff,
            (isFormalRule_solvedPS hPlo0 hPloA).1, (isFormalRule_solvedPS hPup0 hPupA).1, psRestrictF]
        · constructor
          · simp only [psRestrictF, PowerSeries.coeff_mk, hlo_c1, map_add, map_mul, algHom_C, algebraMap_eq]
            simp [restrictF]
          · simp only [psRestrictF, PowerSeries.coeff_mk, hup_c1, map_sum, map_mul, algHom_C, algebraMap_eq]
            refine Finset.sum_congr rfl fun v _ => ?_
            fin_cases v <;> simp [restrictF]
      · set Q := PowerSeries.coeff n (solvedPS Plo) - PowerSeries.coeff n (psRestrictF {0, 1, 4, 5} (solvedPS Plo))
        set Q' := PowerSeries.coeff n (solvedPS Pup) - PowerSeries.coeff n (psRestrictF {1, 4, 5} (solvedPS Pup))
        have hkern : ∀ i j : Fin 4,
            pairLinOp (C α * X 1 + C β * X 4 + C γ * X 5) (![0, α', 0, 0, β', γ', 0] : Fin 7 → K) Q Q' i =
            pairLinOp (C α * X 1 + C β * X 4 + C γ * X 5) (![0, α', 0, 0, β', γ', 0] : Fin 7 → K) Q Q' j := by
          intro i j
          have h1 := first_deviation (isFormalRule_solvedPS hPlo0 hPloA) (isFormalRule_solvedPS hPup0 hPupA)
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPlo0 hPloA))
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPup0 hPupA))
            hn2 (fun k hk => (ih k hk).1) (fun k hk => (ih k hk).2) hup_c1 i
          have h2 := first_deviation (isFormalRule_solvedPS hPlo0 hPloA) (isFormalRule_solvedPS hPup0 hPupA)
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPlo0 hPloA))
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPup0 hPupA))
            hn2 (fun k hk => (ih k hk).1) (fun k hk => (ih k hk).2) hup_c1 j
          rw [hlo_c1] at h1 h2
          rw [← h1, ← h2, hcons i j, hcons_F i j]
        have hQhom : Q.IsHomogeneous n :=
          ((isFormalRule_solvedPS hPlo0 hPloA).2 n).sub
            ((isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPlo0 hPloA)).2 n)
        have hres_idem : ∀ (F : Finset (Fin 7)) (p : MvPolynomial (Fin 7) K),
            restrictF F (restrictF F p) = restrictF F p := fun F p => by
          have hcomp : (restrictF (K := K) F).comp (restrictF F) = restrictF F := by
            apply MvPolynomial.algHom_ext; intro i
            by_cases hi : i ∈ F <;> simp [restrictF, hi]
          exact AlgHom.congr_fun hcomp p
        have hQres : restrictF {0, 1, 4, 5} Q = 0 := by
          dsimp only [Q]; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub, hres_idem, sub_self]
        have hQ'res : restrictF {1, 4, 5} Q' = 0 := by
          dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub, hres_idem, sub_self]
        have ⟨hQ0, hQ'0⟩ := facep_kernel_zero hα hβ hγ hβ' hγ' hn2 hQhom hQres hQ'res hkern
        exact ⟨sub_eq_zero.mp hQ0, sub_eq_zero.mp hQ'0⟩
  -- `solvedPS Pup` misses `X 0`: contradiction by Lemma 90.3 (4)!
  have hmiss : ∀ k : ℕ, (0 : Fin 7) ∉ (PowerSeries.coeff k (solvedPS Pup)).vars := fun k => by
    rw [(hrig k).2]
    simp only [psRestrictF, PowerSeries.coeff_mk, restrictF]
    refine notMem_vars_aeval (σ := Fin 7) (K := K) fun l _ => ?_
    fin_cases l <;> simp
  exact false_of_solvedPS_missing_var hR hIrr hvars (x₀ := O2MainConditional.loPt a₁ a₂ a₃ a₄)
    (by rw [ha4]; exact eval_loPt_solve hR hupS)
    (by rw [← grad_trAt_zero hR (O2MainConditional.loPt a₁ a₂ a₃ a₄) 7]; exact hPupA)
    (v := 0) hmiss

/-- Face-r (`IsFaceR`) is impossible, by reversal `psRev` reducing to Face-p. -/
theorem not_facer [IsAlgClosed K] [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (hvars : R.vars = Finset.univ)
    (hGA : GenericAgree (evalP R)) (hsp : SplitLevel R) (D : SplitDatum R)
    (hfr : IsFaceR R D) : False := by
  haveI : Infinite K := CharZero.infinite K
  obtain ⟨hlo3, hlo5, hlo6, hlo1, hlo2, hlo4, hup3, hup5, hup6, hup1, hup2, hup4⟩ := hfr
  obtain ⟨a₀, a₁, a₂, hγv, hPv, hPupv, _, ha3, ha4, hpj, hloIff, hupIff⟩ :=
    exists_generic_levelDatum hR hGA D 1 (by simp) one_ne_zero
  set a₃ := -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ
  set a₄ := -eval ![a₁, a₂, a₃, 0] (levelConst R) / eval ![a₁, a₂, a₃, 0] (levelPivot R)
  have hloS : slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
  have hupS : slope (evalP R) (loPt a₁ a₂ a₃ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
  set Plo := trAt (loPt a₀ a₁ a₂ a₃) R
  set Pup := trAt (loPt a₁ a₂ a₃ a₄) R
  have hPlo0 : eval 0 Plo = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0
    rw [eval_zero_trAt hR, ha3]; exact eval_loPt_solve hR hloS
  have hPup0 : eval 0 Pup = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0
    rw [eval_zero_trAt hR, ha4]; exact eval_loPt_solve hR hupS
  have hPloA : eval 0 (pderiv 7 Plo) ≠ 0 := eval_pderiv7_trAt_loPt hR hPv
  have hPupA : eval 0 (pderiv 7 Pup) ≠ 0 := eval_pderiv7_trAt_loPt hR hPupv
  set f_lo := psRev (solvedPS Plo)
  set f_up := psRev (solvedPS Pup)
  have hcons : FormalPairCons f_lo f_up :=
    formalPairCons_psRev (formalPairCons_of_levelDatum hR hGA hloS ha3 hupS ha4)
  have hres0 : psRestrictF {0} f_lo = 0 := by
    have h0 := restrictF_zero_solvedPS_eq_zero hR D hγv rfl hPv
    refine PowerSeries.ext fun k => ?_
    simp only [psRestrictF, f_lo, psRev, PowerSeries.coeff_mk, map_zero]
    have hcomp : (restrictF (K := K) {0}).comp (rename rev7) =
        (rename rev7).comp (restrictF (K := K) {0}) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [restrictF, rev7]
    have hk := congrArg (PowerSeries.coeff k) h0
    simp only [psRestrictF, PowerSeries.coeff_mk, map_zero] at hk
    rw [show restrictF {0} (rename rev7 (PowerSeries.coeff k (solvedPS Plo))) =
      rename rev7 (restrictF {0} (PowerSeries.coeff k (solvedPS Plo))) from
      AlgHom.congr_fun hcomp _, hk, map_zero]
  have hcons_F : FormalPairCons (psRestrictF {0, 1, 4, 5} f_lo) (psRestrictF {1, 4, 5} f_up) :=
    formalPairCons_facep_restrict hcons hres0
  set α := -eval 0 (pderiv (3 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  set β := -eval 0 (pderiv (6 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  set γ := -eval 0 (pderiv (5 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  set α' := -eval 0 (pderiv (3 : Fin 7).castSucc Pup) / eval 0 (pderiv 7 Pup)
  set β' := -eval 0 (pderiv (6 : Fin 7).castSucc Pup) / eval 0 (pderiv 7 Pup)
  set γ' := -eval 0 (pderiv (5 : Fin 7).castSucc Pup) / eval 0 (pderiv 7 Pup)
  have hα : α ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hloIff 3).mp hlo3)) hPloA
  have hβ : β ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hloIff 6).mp hlo6)) hPloA
  have hγ : γ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hloIff 5).mp hlo5)) hPloA
  have hβ' : β' ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hupIff 6).mp hup6)) hPupA
  have hγ' : γ' ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hupIff 5).mp hup5)) hPupA
  have hlo0 : eval 0 (pderiv (0 : Fin 7).castSucc Plo) = 0 :=
    (hloIff 0).mpr (gLoPoly_zero_eq_zero hR hsp D.hγδ D.hPne)
  have hup0 : eval 0 (pderiv (0 : Fin 7).castSucc Pup) = 0 := by
    have h1 : eval 0 (pderiv 7 Plo) * eval 0 (pderiv (0 : Fin 7).castSucc Pup) =
        eval 0 (pderiv (1 : Fin 7).castSucc Plo) * eval 0 (pderiv (6 : Fin 7).castSucc Pup) := hpj.1
    have h1' : eval 0 (pderiv (1 : Fin 7).castSucc Plo) = 0 := (hloIff 1).mpr hlo1
    rw [h1', zero_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hPloA
  have hlo_c1 : PowerSeries.coeff 1 f_lo = C α * X 1 + C β * X 4 + C γ * X 5 := by
    dsimp only [f_lo, psRev]; rw [PowerSeries.coeff_mk, coeff_one_solvedPS hPlo0 hPloA, map_sum, Fin.sum_univ_seven]
    have h1 : eval 0 (pderiv (1 : Fin 7).castSucc Plo) = 0 := (hloIff 1).mpr hlo1
    have h2 : eval 0 (pderiv (2 : Fin 7).castSucc Plo) = 0 := (hloIff 2).mpr hlo2
    have h4 : eval 0 (pderiv (4 : Fin 7).castSucc Plo) = 0 := (hloIff 4).mpr hlo4
    simp only [α, β, γ, ← eval_zero, hlo0, h1, h2, h4, neg_zero, zero_div, map_zero, zero_mul,
      zero_add, add_zero, map_mul, rename_C, rename_X, rev7, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val, Matrix.head_cons]
    ring
  have hup_c1 : PowerSeries.coeff 1 f_up =
      ∑ v : Fin 7, C ((![0, α', 0, 0, β', γ', 0] : Fin 7 → K) v) * X v := by
    dsimp only [f_up, psRev]; rw [PowerSeries.coeff_mk, coeff_one_solvedPS hPup0 hPupA, map_sum,
      Fin.sum_univ_seven, Fin.sum_univ_seven]
    have h1 : eval 0 (pderiv (1 : Fin 7).castSucc Pup) = 0 := (hupIff 1).mpr hup1
    have h2 : eval 0 (pderiv (2 : Fin 7).castSucc Pup) = 0 := (hupIff 2).mpr hup2
    have h4 : eval 0 (pderiv (4 : Fin 7).castSucc Pup) = 0 := (hupIff 4).mpr hup4
    simp only [α', β', γ', ← eval_zero, hup0, h1, h2, h4, neg_zero, zero_div, map_zero, zero_mul,
      zero_add, add_zero, map_mul, rename_C, rename_X, rev7, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
    ring
  have hrig : ∀ n : ℕ,
      PowerSeries.coeff n f_lo = PowerSeries.coeff n (psRestrictF {0, 1, 4, 5} f_lo) ∧
      PowerSeries.coeff n f_up = PowerSeries.coeff n (psRestrictF {1, 4, 5} f_up) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n 2 with hlt | hn2
      · interval_cases n
        · constructor <;> simp [f_lo, f_up, PowerSeries.coeff_zero_eq_constantCoeff,
            (isFormalRule_psRev (isFormalRule_solvedPS hPlo0 hPloA)).1,
            (isFormalRule_psRev (isFormalRule_solvedPS hPup0 hPupA)).1, psRestrictF]
        · constructor
          · simp only [psRestrictF, PowerSeries.coeff_mk, hlo_c1, map_add, map_mul, algHom_C, algebraMap_eq]
            simp [restrictF]
          · simp only [psRestrictF, PowerSeries.coeff_mk, hup_c1, map_sum, map_mul, algHom_C, algebraMap_eq]
            refine Finset.sum_congr rfl fun v _ => ?_
            fin_cases v <;> simp [restrictF]
      · set Q := PowerSeries.coeff n f_lo - PowerSeries.coeff n (psRestrictF {0, 1, 4, 5} f_lo)
        set Q' := PowerSeries.coeff n f_up - PowerSeries.coeff n (psRestrictF {1, 4, 5} f_up)
        have hkern : ∀ i j : Fin 4,
            pairLinOp (C α * X 1 + C β * X 4 + C γ * X 5) (![0, α', 0, 0, β', γ', 0] : Fin 7 → K) Q Q' i =
            pairLinOp (C α * X 1 + C β * X 4 + C γ * X 5) (![0, α', 0, 0, β', γ', 0] : Fin 7 → K) Q Q' j := by
          intro i j
          have h1 := first_deviation
            (isFormalRule_psRev (isFormalRule_solvedPS hPlo0 hPloA))
            (isFormalRule_psRev (isFormalRule_solvedPS hPup0 hPupA))
            (isFormalRule_psRestrictF _ (isFormalRule_psRev (isFormalRule_solvedPS hPlo0 hPloA)))
            (isFormalRule_psRestrictF _ (isFormalRule_psRev (isFormalRule_solvedPS hPup0 hPupA)))
            hn2 (fun k hk => (ih k hk).1) (fun k hk => (ih k hk).2) hup_c1 i
          have h2 := first_deviation
            (isFormalRule_psRev (isFormalRule_solvedPS hPlo0 hPloA))
            (isFormalRule_psRev (isFormalRule_solvedPS hPup0 hPupA))
            (isFormalRule_psRestrictF _ (isFormalRule_psRev (isFormalRule_solvedPS hPlo0 hPloA)))
            (isFormalRule_psRestrictF _ (isFormalRule_psRev (isFormalRule_solvedPS hPup0 hPupA)))
            hn2 (fun k hk => (ih k hk).1) (fun k hk => (ih k hk).2) hup_c1 j
          rw [hlo_c1] at h1 h2
          rw [← h1, ← h2, hcons i j, hcons_F i j]
        have hQhom : Q.IsHomogeneous n :=
          ((isFormalRule_psRev (isFormalRule_solvedPS hPlo0 hPloA)).2 n).sub
            ((isFormalRule_psRestrictF _ (isFormalRule_psRev (isFormalRule_solvedPS hPlo0 hPloA))).2 n)
        have hres_idem : ∀ (F : Finset (Fin 7)) (p : MvPolynomial (Fin 7) K),
            restrictF F (restrictF F p) = restrictF F p := fun F p => by
          have hcomp : (restrictF (K := K) F).comp (restrictF F) = restrictF F := by
            apply MvPolynomial.algHom_ext; intro i
            by_cases hi : i ∈ F <;> simp [restrictF, hi]
          exact AlgHom.congr_fun hcomp p
        have hQres : restrictF {0, 1, 4, 5} Q = 0 := by
          dsimp only [Q]; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub, hres_idem, sub_self]
        have hQ'res : restrictF {1, 4, 5} Q' = 0 := by
          dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub, hres_idem, sub_self]
        have ⟨hQ0, hQ'0⟩ := facep_kernel_zero hα hβ hγ hβ' hγ' hn2 hQhom hQres hQ'res hkern
        exact ⟨sub_eq_zero.mp hQ0, sub_eq_zero.mp hQ'0⟩
  -- `solvedPS Pup` misses `X 0` (since `rev7 0 = 0`):
  have hmiss : ∀ k : ℕ, (0 : Fin 7) ∉ (PowerSeries.coeff k (solvedPS Pup)).vars := fun k => by
    have hk := (hrig k).2
    have hback : PowerSeries.coeff k (solvedPS Pup) =
        rename rev7 (PowerSeries.coeff k (psRestrictF {1, 4, 5} f_up)) := by
      rw [← hk]; dsimp only [f_up, psRev]; rw [PowerSeries.coeff_mk, rename_rename]
      simp [show rev7 ∘ rev7 = id from funext rev7_invol]
    rw [hback]; simp only [psRestrictF, PowerSeries.coeff_mk, restrictF]
    have hcomp : (rename rev7).comp (aeval fun i : Fin 7 =>
        if i ∈ ({1, 4, 5} : Finset (Fin 7)) then (X i : MvPolynomial (Fin 7) K) else 0) =
        aeval fun i : Fin 7 =>
          if i ∈ ({1, 4, 5} : Finset (Fin 7)) then (X (rev7 i) : MvPolynomial (Fin 7) K) else 0 := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
    rw [show rename rev7 ((aeval fun i : Fin 7 =>
        if i ∈ ({1, 4, 5} : Finset (Fin 7)) then (X i : MvPolynomial (Fin 7) K) else 0)
        (PowerSeries.coeff k f_up)) =
        (aeval fun i : Fin 7 =>
          if i ∈ ({1, 4, 5} : Finset (Fin 7)) then (X (rev7 i) : MvPolynomial (Fin 7) K) else 0)
        (PowerSeries.coeff k f_up) from AlgHom.congr_fun hcomp _]
    refine notMem_vars_aeval (σ := Fin 7) (K := K) fun l _ => ?_
    fin_cases l <;> simp [rev7]
  exact false_of_solvedPS_missing_var hR hIrr hvars (x₀ := O2MainConditional.loPt a₁ a₂ a₃ a₄)
    (by rw [ha4]; exact eval_loPt_solve hR hupS)
    (by rw [← grad_trAt_zero hR (O2MainConditional.loPt a₁ a₂ a₃ a₄) 7]; exact hPupA)
    (v := 0) hmiss

/-! ## Proposition 91.4: Face-q inductive step -/

/-- For any `(F_lo, F_up)` with `F_lo` supported on `{0, 2, 4, 6}` and `F_up` on `{2, 4, 6}`,
`topPS F_lo F_up` satisfies the three equations (91.1) of Proposition 91.4:
`T₁ = T₂`, `T₀ - T₁` is free of `{1, 4, 7, 9}`, and `T₃ - T₂` is free of `{1, 4, 6, 7}`. -/
private theorem faceq_trunc_props (f_lo f_up : PS 7 K) :
    let F_lo := psRestrictF {0, 2, 4, 6} f_lo
    let F_up := psRestrictF {2, 4, 6} f_up
    topPS F_lo F_up 1 = topPS F_lo F_up 2 ∧
    (∀ n : ℕ, ∀ v ∈ ({1, 4, 7, 9} : Finset (Fin 11)),
      pderiv v (PowerSeries.coeff n (topPS F_lo F_up 0 - topPS F_lo F_up 1)) = 0) ∧
    (∀ n : ℕ, ∀ v ∈ ({1, 4, 6, 7} : Finset (Fin 11)),
      pderiv v (PowerSeries.coeff n (topPS F_lo F_up 3 - topPS F_lo F_up 2)) = 0) := by
  intro F_lo F_up
  have h12 : topPS F_lo F_up 1 = topPS F_lo F_up 2 := by
    refine PowerSeries.ext fun n => ?_
    dsimp only [topPS, F_up]
    rw [evalPS7, evalPS7, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine congrArg (PowerSeries.coeff (R := MvPolynomial (Fin 11) K) n) ?_
    have hk : PowerSeries.coeff k (psRestrictF {2, 4, 6} f_up) =
        restrictF {2, 4, 6} (PowerSeries.coeff k f_up) := PowerSeries.coeff_mk _ _
    rw [hk]
    have hcomp : (aeval (upPS F_lo 1)).comp (restrictF (K := K) {2, 4, 6}) =
        (aeval (upPS F_lo 2)).comp (restrictF (K := K) {2, 4, 6}) := by
      apply MvPolynomial.algHom_ext; intro i
      fin_cases i <;> simp [restrictF, upPS, upIdx, upperLow]
    exact AlgHom.congr_fun hcomp (PowerSeries.coeff k f_up)
  -- Helper: if every coordinate `u i` (for `i ∈ F`) has all coefficients free of `v`, then
  -- every coefficient of `evalPS7 (psRestrictF F f) u` has `pderiv v = 0`.
  have hfree_eval : ∀ (F : Finset (Fin 7)) (f : PS 7 K) (u : Fin 7 → PS 11 K) (v : Fin 11),
      (∀ i ∈ F, ∀ m : ℕ, pderiv v (PowerSeries.coeff m (u i)) = 0) →
      ∀ n : ℕ, pderiv v (PowerSeries.coeff n (evalPS7 (psRestrictF F f) u)) = 0 := by
    intro F f u v hu n
    rw [evalPS7, PowerSeries.coeff_mk, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : PowerSeries.coeff k (psRestrictF F f) = restrictF F (PowerSeries.coeff k f) :=
      PowerSeries.coeff_mk _ _
    rw [hk]
    -- Show by induction on `q` that `∀ m, pderiv v (coeff m (aeval u (restrictF F q))) = 0`:
    suffices h : ∀ (q : MvPolynomial (Fin 7) K) (m : ℕ),
        pderiv v (PowerSeries.coeff m (aeval u (restrictF F q))) = 0 from h _ n
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      intro m
      rw [algHom_C, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (PS 11 K),
        ← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_C]
      split_ifs <;> simp
    | add a b ha hb =>
      intro m; rw [map_add, map_add, map_add, map_add, ha m, hb m, add_zero]
    | mul_X a i ha =>
      intro m
      rw [map_mul, map_mul, PowerSeries.coeff_mul, map_sum]
      refine Finset.sum_eq_zero fun pq _ => ?_
      rw [pderiv_mul, ha pq.1, zero_mul, zero_add]
      have hri : restrictF (K := K) F (X i) = if i ∈ F then X i else 0 := by simp [restrictF]
      rw [hri]
      split_ifs with hi
      · rw [aeval_X, hu i hi pq.2, mul_zero]
      · simp
  have hfree_low : ∀ (c : Fin 4) (v : Fin 11),
      (∀ i ∈ ({0, 2, 4, 6} : Finset (Fin 7)), loIdx c i ≠ v) →
      ∀ n : ℕ, pderiv v (PowerSeries.coeff n (evalPS7 F_lo (lowPS c))) = 0 := fun c v hne =>
    hfree_eval {0, 2, 4, 6} f_lo (lowPS c) v fun i hi m => by
      cases m with
      | zero => simp [lowPS]
      | succ m' =>
        simp only [lowPS, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
        split_ifs
        · exact pderiv_X_of_ne (hne i hi)
        · simp
  have h01 : ∀ n : ℕ, ∀ v ∈ ({1, 4, 7, 9} : Finset (Fin 11)),
      pderiv v (PowerSeries.coeff n (topPS F_lo F_up 0 - topPS F_lo F_up 1)) = 0 := by
    intro n v hv
    rw [map_sub, map_sub]
    have hv_ne6 : (6 : Fin 11) ≠ v := by revert hv; fin_cases v <;> decide
    have hv_ne8 : (8 : Fin 11) ≠ v := by revert hv; fin_cases v <;> decide
    have hlo0 : ∀ j ∈ ({0, 2, 4, 6} : Finset (Fin 7)), loIdx 0 j ≠ v := by
      intro j hj; revert hj hv; fin_cases j <;> fin_cases v <;> decide
    have hlo2 : ∀ j ∈ ({0, 2, 4, 6} : Finset (Fin 7)), loIdx 2 j ≠ v := by
      intro j hj; revert hj hv; fin_cases j <;> fin_cases v <;> decide
    have hlo3 : ∀ j ∈ ({0, 2, 4, 6} : Finset (Fin 7)), loIdx 3 j ≠ v := by
      intro j hj; revert hj hv; fin_cases j <;> fin_cases v <;> decide
    have h0 : pderiv v (PowerSeries.coeff n (topPS F_lo F_up 0)) = 0 := by
      refine hfree_eval {2, 4, 6} f_up (upPS F_lo 0) v (fun i hi m => ?_) n
      fin_cases i
      · simp at hi
      · simp at hi
      · cases m with
        | zero => simp [upPS, upIdx]
        | succ m' =>
          by_cases hm : m' = 0
          · subst hm; simp [upPS, upIdx, pderiv_X_of_ne hv_ne6]
          · simp [upPS, upIdx, PowerSeries.coeff_X, hm]
      · simp at hi
      · exact hfree_low 0 v hlo0 m
      · simp at hi
      · exact hfree_low 2 v hlo2 m
    have h1 : pderiv v (PowerSeries.coeff n (topPS F_lo F_up 1)) = 0 := by
      refine hfree_eval {2, 4, 6} f_up (upPS F_lo 1) v (fun i hi m => ?_) n
      fin_cases i
      · simp at hi
      · simp at hi
      · cases m with
        | zero => simp [upPS, upIdx]
        | succ m' =>
          by_cases hm : m' = 0
          · subst hm; simp [upPS, upIdx, pderiv_X_of_ne hv_ne8]
          · simp [upPS, upIdx, PowerSeries.coeff_X, hm]
      · simp at hi
      · exact hfree_low 0 v hlo0 m
      · simp at hi
      · exact hfree_low 3 v hlo3 m
    rw [h0, h1, sub_self]
  have h32 : ∀ n : ℕ, ∀ v ∈ ({1, 4, 6, 7} : Finset (Fin 11)),
      pderiv v (PowerSeries.coeff n (topPS F_lo F_up 3 - topPS F_lo F_up 2)) = 0 := by
    intro n v hv
    rw [map_sub, map_sub]
    have hv_ne9 : (9 : Fin 11) ≠ v := by revert hv; fin_cases v <;> decide
    have hv_ne8 : (8 : Fin 11) ≠ v := by revert hv; fin_cases v <;> decide
    have hlo0 : ∀ j ∈ ({0, 2, 4, 6} : Finset (Fin 7)), loIdx 0 j ≠ v := by
      intro j hj; revert hj hv; fin_cases j <;> fin_cases v <;> decide
    have hlo1 : ∀ j ∈ ({0, 2, 4, 6} : Finset (Fin 7)), loIdx 1 j ≠ v := by
      intro j hj; revert hj hv; fin_cases j <;> fin_cases v <;> decide
    have hlo3 : ∀ j ∈ ({0, 2, 4, 6} : Finset (Fin 7)), loIdx 3 j ≠ v := by
      intro j hj; revert hj hv; fin_cases j <;> fin_cases v <;> decide
    have h3 : pderiv v (PowerSeries.coeff n (topPS F_lo F_up 3)) = 0 := by
      refine hfree_eval {2, 4, 6} f_up (upPS F_lo 3) v (fun i hi m => ?_) n
      fin_cases i
      · simp at hi
      · simp at hi
      · cases m with
        | zero => simp [upPS, upIdx]
        | succ m' =>
          by_cases hm : m' = 0
          · subst hm; simp [upPS, upIdx, pderiv_X_of_ne hv_ne9]
          · simp [upPS, upIdx, PowerSeries.coeff_X, hm]
      · simp at hi
      · exact hfree_low 1 v hlo1 m
      · simp at hi
      · exact hfree_low 3 v hlo3 m
    have h2 : pderiv v (PowerSeries.coeff n (topPS F_lo F_up 2)) = 0 := by
      refine hfree_eval {2, 4, 6} f_up (upPS F_lo 2) v (fun i hi m => ?_) n
      fin_cases i
      · simp at hi
      · simp at hi
      · cases m with
        | zero => simp [upPS, upIdx]
        | succ m' =>
          by_cases hm : m' = 0
          · subst hm; simp [upPS, upIdx, pderiv_X_of_ne hv_ne8]
          · simp [upPS, upIdx, PowerSeries.coeff_X, hm]
      · simp at hi
      · exact hfree_low 0 v hlo0 m
      · simp at hi
      · exact hfree_low 3 v hlo3 m
    rw [h3, h2, sub_self]
  exact ⟨h12, h01, h32⟩

/-- Half-lemma for Proposition 91.4: from `E₃ - E₂` free of `{1, 4, 6, 7}` and `Q'(up 1) = Q'(up 2)`,
derive `pderiv 1 Q` depends only on `{0, 1, 2, 4}`, `pderiv 0 Q` is free of `3, 5`, and
the exact formula for `Q'(t) - Q'(0, 0, t 2, t 3, t 4, t 6, t 6)`. -/
private theorem faceq_half_derivs [CharZero K] {α β γ α' β' γ' : K}
    (hβ' : β' ≠ 0) {Q Q' : MvPolynomial (Fin 7) K}
    (h32 : ∀ v ∈ ({1, 4, 6, 7} : Finset (Fin 11)),
      pderiv v (pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 3 -
        pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 2) = 0) :
    (∀ w ∈ ({3, 5, 6} : Finset (Fin 7)), pderiv w (pderiv 1 Q) = 0) ∧
    (pderiv 3 (pderiv 0 Q) = 0 ∧ pderiv 5 (pderiv 0 Q) = 0) := by
  haveI : Infinite K := CharZero.infinite K
  set ℓ : MvPolynomial (Fin 7) K := C α * X 2 + C β * X 4 + C γ * X 6
  set h : Fin 7 → K := ![0, 0, α', 0, β', 0, γ']
  have hE32_eq : pairLinOp ℓ h Q Q' 3 - pairLinOp ℓ h Q Q' 2 =
      aeval (upLin ℓ 3) Q' - aeval (upLin ℓ 2) Q' +
      C β' * (aeval (fun i => X (loIdx 1 i)) Q - aeval (fun i => X (loIdx 0 i)) Q) := by
    simp only [pairLinOp, upperLow, h, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val, map_zero, zero_mul, add_zero]
    ring
  -- `pderiv 1` kills `up 3` and `up 2`, leaving `β' * (∂₁Q(lo 1) - ∂₁Q(lo 0)) = 0`:
  have h1 := h32 1 (by decide)
  rw [hE32_eq, map_add, map_sub,
    pderiv_aeval_zero_face 1 _ (fun i => by fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, pderiv_C_mul, pderiv_X_of_ne]) Q',
    pderiv_aeval_zero_face 1 _ (fun i => by fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, pderiv_C_mul, pderiv_X_of_ne]) Q',
    sub_self, zero_add, pderiv_C_mul, map_sub,
    pderiv_aeval_var_fin7 1 1 _ (by simp [loIdx]) (fun i hi => by fin_cases i; all_goals first | exact absurd rfl hi | simp [loIdx, pderiv_X_of_ne]) Q,
    pderiv_aeval_var_fin7 1 1 _ (by simp [loIdx]) (fun i hi => by fin_cases i; all_goals first | exact absurd rfl hi | simp [loIdx, pderiv_X_of_ne]) Q] at h1
  have h1' : aeval (fun i => X (loIdx 1 i)) (pderiv 1 Q) = aeval (fun i => X (loIdx 0 i)) (pderiv 1 Q) :=
    sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by simp [hβ']))
  have hd1 : ∀ w ∈ ({3, 5, 6} : Finset (Fin 7)), pderiv w (pderiv 1 Q) = 0 := by
    intro w hw
    have hind : ∀ t : Fin 7 → K,
        eval t (pderiv 1 Q) = eval ![t 0, t 1, t 2, 0, t 4, 0, 0] (pderiv 1 Q) := fun t => by
      have he := congrArg (MvPolynomial.eval ![t 0, t 1, t 2, 0, t 3, t 4, 0, t 5, 0, t 6, 0]) h1'
      rw [eval_aeval_subst, eval_aeval_subst] at he
      have hl1 : (fun i : Fin 7 => eval ![t 0, t 1, t 2, 0, t 3, t 4, 0, t 5, 0, t 6, 0]
          (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) = t := by funext i; fin_cases i <;> simp [loIdx]
      have hl0 : (fun i : Fin 7 => eval ![t 0, t 1, t 2, 0, t 3, t 4, 0, t 5, 0, t 6, 0]
          (X (loIdx 0 i) : MvPolynomial (Fin 11) K)) = ![t 0, t 1, t 2, 0, t 4, 0, 0] := by
        funext i; fin_cases i <;> simp [loIdx]
      rwa [hl1, hl0] at he
    have hpeq : pderiv 1 Q = aeval ![X 0, X 1, X 2, 0, X 4, 0, 0] (pderiv 1 Q) := by
      refine MvPolynomial.funext fun t => ?_
      rw [eval_aeval_subst, hind t]; congr 2; funext i; fin_cases i <;> simp
    rw [hpeq]
    exact pderiv_aeval_zero_face w _ (fun i => by revert hw; fin_cases i <;> fin_cases w <;> simp [pderiv_X_of_ne]) _
  -- `pderiv 0` kills `up 3` and `up 2`, so `∂₀Q(lo 1) - ∂₀Q(lo 0)` is free of `4` and `6`:
  have hp0_eq : pderiv (0 : Fin 11) (pairLinOp ℓ h Q Q' 3 - pairLinOp ℓ h Q Q' 2) =
      C β' * (aeval (fun i => X (loIdx 1 i)) (pderiv 0 Q) -
              aeval (fun i => X (loIdx 0 i)) (pderiv 0 Q)) := by
    rw [hE32_eq, map_add, map_sub,
      pderiv_aeval_zero_face 0 _ (fun i => by fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, pderiv_C_mul, pderiv_X_of_ne]) Q',
      pderiv_aeval_zero_face 0 _ (fun i => by fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, pderiv_C_mul, pderiv_X_of_ne]) Q',
      sub_self, zero_add, pderiv_C_mul, map_sub,
      pderiv_aeval_var_fin7 0 0 _ (by simp [loIdx]) (fun i hi => by fin_cases i; all_goals first | exact absurd rfl hi | simp [loIdx, pderiv_X_of_ne]) Q,
      pderiv_aeval_var_fin7 0 0 _ (by simp [loIdx]) (fun i hi => by fin_cases i; all_goals first | exact absurd rfl hi | simp [loIdx, pderiv_X_of_ne]) Q]
  have hd03 : pderiv 3 (pderiv 0 Q) = 0 := by
    have h4 := congrArg (pderiv (0 : Fin 11)) (h32 4 (by decide))
    rw [map_zero, pderiv_comm_face, hp0_eq, pderiv_C_mul, map_sub,
      pderiv_aeval_var_fin7 4 3 _ (by simp [loIdx]) (fun i hi => by fin_cases i; all_goals first | exact absurd rfl hi | simp [loIdx, pderiv_X_of_ne]),
      pderiv_aeval_zero_face 4 _ (fun i => by fin_cases i <;> simp [loIdx, pderiv_X_of_ne]),
      sub_zero] at h4
    have h4' := (mul_eq_zero.mp h4).resolve_left (by simp [hβ'])
    refine MvPolynomial.funext fun t => ?_
    rw [map_zero]
    have he := congrArg (MvPolynomial.eval ![t 0, t 1, t 2, 0, t 3, t 4, 0, t 5, 0, t 6, 0]) h4'
    rw [map_zero, eval_aeval_subst] at he
    have hl1 : (fun i : Fin 7 => eval ![t 0, t 1, t 2, 0, t 3, t 4, 0, t 5, 0, t 6, 0]
        (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) = t := by funext i; fin_cases i <;> simp [loIdx]
    rwa [hl1] at he
  have hd05 : pderiv 5 (pderiv 0 Q) = 0 := by
    have h6 := congrArg (pderiv (0 : Fin 11)) (h32 6 (by decide))
    rw [map_zero, pderiv_comm_face, hp0_eq, pderiv_C_mul, map_sub,
      pderiv_aeval_zero_face 6 _ (fun i => by fin_cases i <;> simp [loIdx, pderiv_X_of_ne]),
      pderiv_aeval_var_fin7 6 5 _ (by simp [loIdx]) (fun i hi => by fin_cases i; all_goals first | exact absurd rfl hi | simp [loIdx, pderiv_X_of_ne]),
      zero_sub, mul_neg, neg_eq_zero] at h6
    have h6' := (mul_eq_zero.mp h6).resolve_left (by simp [hβ'])
    refine MvPolynomial.funext fun t => ?_
    rw [map_zero]
    have he := congrArg (MvPolynomial.eval ![t 0, t 1, t 2, t 3, 0, t 4, t 5, 0, t 6, 0, 0]) h6'
    rw [map_zero, eval_aeval_subst] at he
    have hl0 : (fun i : Fin 7 => eval ![t 0, t 1, t 2, t 3, 0, t 4, t 5, 0, t 6, 0, 0]
        (X (loIdx 0 i) : MvPolynomial (Fin 11) K)) = t := by funext i; fin_cases i <;> simp [loIdx]
    rwa [hl0] at he
  exact ⟨hd1, hd03, hd05⟩

private theorem hlo_idx_face (c : Fin 4) (i : Fin 7) :
    rev11 (loIdx c i) = loIdx (rev4 c) (rev7 i) := by
  fin_cases c <;> fin_cases i <;> rfl

private theorem hup_idx_face (l : Fin 4) (j : Fin 4) :
    rev11 (upIdx l j) = upIdx (rev4 l) (![0, 3, 2, 1] j) := by
  fin_cases l <;> fin_cases j <;> rfl

private theorem hul_face (l : Fin 4) (j : Fin 3) :
    rev4 (upperLow l j) = upperLow (rev4 l) (![2, 1, 0] j) := by
  fin_cases l <;> fin_cases j <;> rfl

private theorem rename_rev11_pairLinOp_gen
    (ℓ ℓ' : MvPolynomial (Fin 7) K)
    (hℓ_rev : ∀ c : Fin 4, rename rev11 (linLow ℓ c) = linLow ℓ' (rev4 c))
    (h h' : Fin 7 → K) (h4 : h 4 = h' 6) (h5 : h 5 = 0) (h5' : h' 5 = 0) (h6 : h 6 = h' 4)
    (Q Q' : MvPolynomial (Fin 7) K) (l : Fin 4) :
    rename rev11 (pairLinOp ℓ h Q Q' l) =
      pairLinOp ℓ' h' (rename rev7 Q) (rename rev7 Q') (rev4 l) := by
  have hlo_rev : ∀ c : Fin 4,
      (rename rev11).comp (aeval (fun i => (X (loIdx c i) : MvPolynomial (Fin 11) K))) =
        (aeval (fun i => (X (loIdx (rev4 c) i) : MvPolynomial (Fin 11) K))).comp (rename rev7) := fun c => by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, aeval_X, rename_X, hlo_idx_face]
  have hup_rev : (rename rev11).comp (aeval (upLin ℓ l)) =
      (aeval (upLin ℓ' (rev4 l))).comp (rename rev7) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, aeval_X, rename_X]
    fin_cases i
    · change rename rev11 (X (upIdx l 0)) = X (upIdx (rev4 l) 0)
      rw [rename_X]; exact congrArg (X (R := K)) (hup_idx_face l 0)
    · change rename rev11 (X (upIdx l 1)) = X (upIdx (rev4 l) 3)
      rw [rename_X]; exact congrArg (X (R := K)) (hup_idx_face l 1)
    · change rename rev11 (X (upIdx l 2)) = X (upIdx (rev4 l) 2)
      rw [rename_X]; exact congrArg (X (R := K)) (hup_idx_face l 2)
    · change rename rev11 (X (upIdx l 3)) = X (upIdx (rev4 l) 1)
      rw [rename_X]; exact congrArg (X (R := K)) (hup_idx_face l 3)
    · change rename rev11 (linLow ℓ (upperLow l 0)) = linLow ℓ' (upperLow (rev4 l) 2)
      rw [hℓ_rev, hul_face l 0]; rfl
    · change rename rev11 (linLow ℓ (upperLow l 1)) = linLow ℓ' (upperLow (rev4 l) 1)
      rw [hℓ_rev, hul_face l 1]; rfl
    · change rename rev11 (linLow ℓ (upperLow l 2)) = linLow ℓ' (upperLow (rev4 l) 0)
      rw [hℓ_rev, hul_face l 2]; rfl
  have hup_Q' : rename rev11 (aeval (upLin ℓ l) Q') = aeval (upLin ℓ' (rev4 l)) (rename rev7 Q') := by
    simpa only [AlgHom.comp_apply] using AlgHom.congr_fun hup_rev Q'
  have hlo_Q : ∀ c : Fin 4, rename rev11 (aeval (fun i => (X (loIdx c i) : MvPolynomial (Fin 11) K)) Q) =
      aeval (fun i => (X (loIdx (rev4 c) i) : MvPolynomial (Fin 11) K)) (rename rev7 Q) := fun c => by
    simpa only [AlgHom.comp_apply] using AlgHom.congr_fun (hlo_rev c) Q
  have hul0 : rev4 (upperLow l 0) = upperLow (rev4 l) 2 := hul_face l 0
  have hul2 : rev4 (upperLow l 2) = upperLow (rev4 l) 0 := hul_face l 2
  rw [pairLinOp, pairLinOp, map_add, map_add, map_add, map_mul, map_mul, map_mul,
    rename_C, rename_C, rename_C, hup_Q', hlo_Q, hlo_Q, hlo_Q,
    h4, h5, h5', h6, hul0, hul2, map_zero, zero_mul, add_zero, zero_mul, add_zero]
  exact add_right_comm _ _ _

/-- Reversal of `pairLinOp` on Face-q: `rename rev11` conjugates `(Q, Q')` with `(α, β, γ, α', β', γ')`
to `(rename rev7 Q, rename rev7 Q')` with `(α, γ, β, α', γ', β')` and swaps `0 ↔ 3, 1 ↔ 2`. -/
private theorem rename_rev11_pairLinOp_faceq {α β γ α' β' γ' : K}
    (Q Q' : MvPolynomial (Fin 7) K) (l : Fin 4) :
    rename rev11 (pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' l) =
      pairLinOp (C α * X 2 + C γ * X 4 + C β * X 6) (![0, 0, α', 0, γ', 0, β'] : Fin 7 → K)
        (rename rev7 Q) (rename rev7 Q') (rev4 l) :=
  rename_rev11_pairLinOp_gen _ _ (fun c => by
    fin_cases c <;> (simp [linLow, loIdx, rev11, rev4]; exact add_right_comm _ _ _))
    _ _ rfl rfl rfl rfl Q Q' l

private theorem pderiv_rename_invol {σ : Type*} [DecidableEq σ] (f : σ → σ) (hf : Function.Involutive f)
    (v : σ) (p : MvPolynomial σ K) :
    pderiv v (rename f p) = rename f (pderiv (f v) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, ha, rename_X, pderiv_X, pderiv_X]
    by_cases h : i = f v
    · subst h; rw [hf v]; simp
    · have h' : f i ≠ v := fun he => h (by have := congrArg f he; rwa [hf i] at this)
      simp [h, h']

set_option maxHeartbeats 1200000 in
/-- **Proposition 91.4 (rigidity half + `degreeOf 0 ≤ 1`)**: if `(Q, Q')` of degree `n ≥ 2`
satisfies the three conditions of Proposition 91.4, `restrictF {0, 2, 4, 6} Q = 0`,
`restrictF {2, 4, 6} Q' = 0`, and `Q'.degreeOf 0 ≤ 1`, then `Q = 0 ∧ Q' = 0`. -/
theorem faceq_kernel_zero [CharZero K] {α β γ α' β' γ' : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hβ' : β' ≠ 0) (hγ' : γ' ≠ 0)
    (hrel : γ' * β = β' * γ)
    {n : ℕ} (hn : 2 ≤ n) {Q Q' : MvPolynomial (Fin 7) K}
    (hQhom : Q.IsHomogeneous n) (hQ'hom : Q'.IsHomogeneous n)
    (hQres : restrictF {0, 2, 4, 6} Q = 0)
    (hQ'res : restrictF {2, 4, 6} Q' = 0)
    (hQ'ma0 : Q'.degreeOf 0 ≤ 1)
    (h12 : pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 1 =
      pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 2)
    (h01 : ∀ v ∈ ({1, 4, 7, 9} : Finset (Fin 11)),
      pderiv v (pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 0 -
        pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 1) = 0)
    (h32 : ∀ v ∈ ({1, 4, 6, 7} : Finset (Fin 11)),
      pderiv v (pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 3 -
        pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 2) = 0) :
    Q = 0 ∧ Q' = 0 := by
  haveI : Infinite K := CharZero.infinite K
  set ℓ : MvPolynomial (Fin 7) K := C α * X 2 + C β * X 4 + C γ * X 6
  set h : Fin 7 → K := ![0, 0, α', 0, β', 0, γ']
  -- Mirror hypotheses on `(rename rev7 Q, rename rev7 Q')` with `β ↔ γ, β' ↔ γ'`:
  have h32_rev : ∀ v ∈ ({1, 4, 6, 7} : Finset (Fin 11)),
      pderiv v (pairLinOp (C α * X 2 + C γ * X 4 + C β * X 6) (![0, 0, α', 0, γ', 0, β'] : Fin 7 → K)
        (rename rev7 Q) (rename rev7 Q') 3 -
        pairLinOp (C α * X 2 + C γ * X 4 + C β * X 6) (![0, 0, α', 0, γ', 0, β'] : Fin 7 → K)
        (rename rev7 Q) (rename rev7 Q') 2) = 0 := by
    intro v hv
    rw [show (3 : Fin 4) = rev4 0 from rfl, show (2 : Fin 4) = rev4 1 from rfl,
      ← rename_rev11_pairLinOp_faceq Q Q' 0, ← rename_rev11_pairLinOp_faceq Q Q' 1,
      ← map_sub, pderiv_rename_invol rev11 rev11_invol]
    have hv' : rev11 v ∈ ({1, 4, 7, 9} : Finset (Fin 11)) := by
      fin_cases v <;> simp_all [rev11]
    rw [h01 (rev11 v) hv', map_zero]
  -- Step 1: `Q'(up 1) = Q'(up 2) = q'(x₂₃, y₁₂₃, y₂₃₄)`!
  have hQ'_12 : aeval (upLin ℓ 1) Q' = aeval (upLin ℓ 2) Q' := by
    simp only [pairLinOp, upperLow, h, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val, map_zero, zero_mul, add_zero] at h12
    linear_combination h12
  obtain ⟨q', hq'_eval⟩ : ∃ q' : MvPolynomial (Fin 3) K, ∀ u v w : K,
      eval ![u, v, w] q' = eval ![0, (v - γ * u) / β, u, 0, v, v - γ * u, w] Q' :=
    ⟨aeval ![0, C β⁻¹ * (X 1 - C γ * X 0), X 0, 0, X 1, X 1 - C γ * X 0, X 2] Q', fun u v w => by
      rw [eval_aeval_subst]; congr 2; funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]⟩
  have hQ'_up2 : ∀ t0 t1 t2 t3 t4 : K,
      eval ![t0, t1, t2, t3, t4, α * t0 + β * t1 + γ * t3, α * t0 + β * t2 + γ * t3] Q' =
        eval ![t2, t4, α * t0 + β * t2 + γ * t3] q' := by
    intro t0 t1 t2 t3 t4
    -- `up 2` at `z = ![0, 0, 0, t0, 0, (t4 - γ t2)/β, t1, 0, t2, 0, t3]` equals `![t0, t1, t2, t3, t4, α t0 + β t1 + γ t3, α t0 + β t2 + γ t3]`!
    let z : Fin 11 → K := ![0, 0, 0, t0, 0, (t4 - γ * t2) / β, t1, 0, t2, 0, t3]
    let z' : Fin 11 → K := ![0, 0, 0, 0, 0, (t4 - γ * t2) / β, 0, 0, t2, 0, (α * t0 + γ * t3) / γ]
    have h1 := congrArg (MvPolynomial.eval z) hQ'_12
    have h2 := congrArg (MvPolynomial.eval z') hQ'_12
    rw [eval_aeval_subst, eval_aeval_subst] at h1 h2
    have hz_u2 : (fun i : Fin 7 => eval z (upLin ℓ 2 i)) =
        ![t0, t1, t2, t3, t4, α * t0 + β * t1 + γ * t3, α * t0 + β * t2 + γ * t3] := by
      funext i; fin_cases i <;>
        simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z, mul_div_cancel₀ _ hβ]
    have hz_u1 : (fun i : Fin 7 => eval z (upLin ℓ 1 i)) =
        ![0, (t4 - γ * t2) / β, t2, 0, t4, t4 - γ * t2, α * t0 + β * t2 + γ * t3] := by
      funext i; fin_cases i <;>
        simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z, mul_div_cancel₀ _ hβ]
    rw [hz_u1, hz_u2] at h1
    rw [← h1, hq'_eval]
  -- Step 2: Decomposition of `Q = P₁(X₁, X₂, X₄) + P₃(X₂, X₃, X₆) + P₅(X₂, X₄, X₅, X₆)`!
  obtain ⟨hd1, hd03, hd05⟩ := faceq_half_derivs hβ' h32
  obtain ⟨hd1_rev, hd03_rev, _⟩ := faceq_half_derivs hγ' h32_rev
  have hd01 : pderiv 1 (pderiv 0 Q) = 0 := by
    have h := congrArg (rename rev7) hd03_rev
    rw [map_zero, show (3 : Fin 7) = rev7 1 from rfl, ← pderiv_rename_invol rev7 rev7_invol 1,
      show (0 : Fin 7) = rev7 0 from rfl, ← pderiv_rename_invol rev7 rev7_invol 0,
      rename_rename, show rev7 ∘ rev7 = id from funext rev7_invol, rename_id] at h
    exact h
  have hd3 : ∀ w ∈ ({1, 4, 5} : Finset (Fin 7)), pderiv w (pderiv 3 Q) = 0 := by
    intro w hw
    have hw' : rev7 w ∈ ({3, 5, 6} : Finset (Fin 7)) := by fin_cases w <;> simp_all [rev7]
    have h := congrArg (rename rev7) (hd1_rev (rev7 w) hw')
    rw [map_zero, ← pderiv_rename_invol rev7 rev7_invol w,
      show (1 : Fin 7) = rev7 3 from rfl, ← pderiv_rename_invol rev7 rev7_invol 3,
      rename_rename, show rev7 ∘ rev7 = id from funext rev7_invol, rename_id] at h
    exact h
  -- `pderiv 0 Q = 0` because `pderiv 0 Q` is free of `1, 3, 5` and `restrictF {0, 2, 4, 6} Q = 0`!
  have hd0 : pderiv 0 Q = 0 := by
    have h1 := notMem_vars_of_pderiv_eq_zero hd01
    have h3 := notMem_vars_of_pderiv_eq_zero hd03
    have h5 := notMem_vars_of_pderiv_eq_zero hd05
    have hres_pd0 : restrictF {0, 2, 4, 6} (pderiv 0 Q) = 0 := by
      have hcomm : ∀ p : MvPolynomial (Fin 7) K,
          pderiv 0 (restrictF {0, 2, 4, 6} p) = restrictF {0, 2, 4, 6} (pderiv 0 p) := fun p => by
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        | mul_X a i ha =>
          rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, ha, pderiv_X]
          fin_cases i <;> simp [restrictF, pderiv_X_of_ne]
      rw [← hcomm Q, hQres, map_zero]
    refine MvPolynomial.funext fun t => ?_
    rw [map_zero]
    have e1 := O2ConjSInfra.eval_update_of_notMem_vars h1 t 0
    have e3 := O2ConjSInfra.eval_update_of_notMem_vars h3 (update t 1 0) 0
    have e5 := O2ConjSInfra.eval_update_of_notMem_vars h5 (update (update t 1 0) 3 0) 0
    rw [← e1, ← e3, ← e5]
    have h0 := congrArg (MvPolynomial.eval t) hres_pd0
    rw [map_zero] at h0; unfold restrictF at h0; rw [eval_aeval_subst] at h0
    have hpt : (fun i : Fin 7 => eval t (if i ∈ ({0, 2, 4, 6} : Finset (Fin 7)) then (X i : MvPolynomial (Fin 7) K) else 0)) =
        update (update (update t 1 0) 3 0) 5 0 := by funext i; fin_cases i <;> simp [update]
    rwa [hpt] at h0
  have h0not : (0 : Fin 7) ∉ Q.vars := notMem_vars_of_pderiv_eq_zero hd0
  -- Also `pderiv 0 (pderiv 1 Q) = 0` and `pderiv 0 (pderiv 3 Q) = 0`:
  have hQ_decomp : ∀ t : Fin 7 → K,
      eval t Q = eval ![0, t 1, t 2, 0, t 4, 0, 0] Q +
        eval ![0, 0, t 2, t 3, 0, 0, t 6] Q +
        eval ![0, 0, t 2, 0, t 4, t 5, t 6] Q := by
    let D := Q - aeval ![0, X 1, X 2, 0, X 4, 0, 0] Q -
      aeval ![0, 0, X 2, X 3, 0, 0, X 6] Q - aeval ![0, 0, X 2, 0, X 4, X 5, X 6] Q
    have hD1 : pderiv 1 D = 0 := by
      dsimp only [D]
      rw [map_sub, map_sub, map_sub,
        pderiv_aeval_zero_face 1 ![0, 0, X 2, X 3, 0, 0, X 6] (fun i => by fin_cases i <;> simp [pderiv_X_of_ne]),
        pderiv_aeval_zero_face 1 ![0, 0, X 2, 0, X 4, X 5, X 6] (fun i => by fin_cases i <;> simp [pderiv_X_of_ne]),
        sub_zero, sub_zero,
        pderiv_aeval_subst_fin7_face 1 ![0, X 1, X 2, 0, X 4, 0, 0] rfl (fun i hi => by fin_cases i; all_goals first | exact absurd rfl hi | simp [pderiv_X_of_ne])]
      refine sub_eq_zero.mpr (MvPolynomial.funext fun t => ?_)
      rw [eval_aeval_subst]
      have h0n : (0 : Fin 7) ∉ (pderiv 1 Q).vars := notMem_vars_pderiv 1 h0not
      have h3n := notMem_vars_of_pderiv_eq_zero (hd1 3 (by decide))
      have h5n := notMem_vars_of_pderiv_eq_zero (hd1 5 (by decide))
      have h6n := notMem_vars_of_pderiv_eq_zero (hd1 6 (by decide))
      rw [← O2ConjSInfra.eval_update_of_notMem_vars h0n t 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars h3n _ 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars h5n _ 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars h6n _ 0]
      congr 2; funext i; fin_cases i <;> simp [update]
    have hD3 : pderiv 3 D = 0 := by
      dsimp only [D]
      rw [map_sub, map_sub, map_sub,
        pderiv_aeval_zero_face 3 ![0, X 1, X 2, 0, X 4, 0, 0] (fun i => by fin_cases i <;> simp [pderiv_X_of_ne]),
        pderiv_aeval_zero_face 3 ![0, 0, X 2, 0, X 4, X 5, X 6] (fun i => by fin_cases i <;> simp [pderiv_X_of_ne]),
        sub_zero, sub_zero,
        pderiv_aeval_subst_fin7_face 3 ![0, 0, X 2, X 3, 0, 0, X 6] rfl (fun i hi => by fin_cases i; all_goals first | exact absurd rfl hi | simp [pderiv_X_of_ne])]
      refine sub_eq_zero.mpr (MvPolynomial.funext fun t => ?_)
      rw [eval_aeval_subst]
      have h0n : (0 : Fin 7) ∉ (pderiv 3 Q).vars := notMem_vars_pderiv 3 h0not
      have h1n := notMem_vars_of_pderiv_eq_zero (hd3 1 (by decide))
      have h4n := notMem_vars_of_pderiv_eq_zero (hd3 4 (by decide))
      have h5n := notMem_vars_of_pderiv_eq_zero (hd3 5 (by decide))
      rw [← O2ConjSInfra.eval_update_of_notMem_vars h0n t 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars h1n _ 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars h4n _ 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars h5n _ 0]
      congr 2; funext i; fin_cases i <;> simp [update]
    have hD0 : D = 0 := by
      have h1n := notMem_vars_of_pderiv_eq_zero hD1
      have h3n := notMem_vars_of_pderiv_eq_zero hD3
      refine MvPolynomial.funext fun t => ?_
      rw [map_zero, ← O2ConjSInfra.eval_update_of_notMem_vars h1n t 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars h3n _ 0]
      dsimp only [D]
      rw [map_sub, map_sub, map_sub, eval_aeval_subst, eval_aeval_subst, eval_aeval_subst]
      have hQres_ev : ∀ a b c : K, eval ![0, 0, a, 0, b, 0, c] Q = 0 := fun a b c => by
        have := congrArg (MvPolynomial.eval ![0, 0, a, 0, b, 0, c]) hQres
        rw [map_zero] at this; unfold restrictF at this; rw [eval_aeval_subst] at this
        have hpt : (fun i : Fin 7 => eval ![0, 0, a, 0, b, 0, c]
            (if i ∈ ({0, 2, 4, 6} : Finset (Fin 7)) then (X i : MvPolynomial (Fin 7) K) else 0)) =
            ![0, 0, a, 0, b, 0, c] := by funext i; fin_cases i <;> simp
        rwa [hpt] at this
      have ha1 : (fun i : Fin 7 => eval (update (update t 1 0) 3 0) (![0, X 1, X 2, 0, X 4, 0, 0] i)) =
          ![0, 0, t 2, 0, t 4, 0, 0] := by funext i; fin_cases i <;> simp [update]
      have ha2 : (fun i : Fin 7 => eval (update (update t 1 0) 3 0) (![0, 0, X 2, X 3, 0, 0, X 6] i)) =
          ![0, 0, t 2, 0, 0, 0, t 6] := by funext i; fin_cases i <;> simp [update]
      have ha3 : (fun i : Fin 7 => eval (update (update t 1 0) 3 0) (![0, 0, X 2, 0, X 4, X 5, X 6] i)) =
          update (update (update t 1 0) 3 0) 0 0 := by funext i; fin_cases i <;> simp [update]
      rw [ha1, ha2, ha3, hQres_ev, hQres_ev, O2ConjSInfra.eval_update_of_notMem_vars h0not]
      ring
    intro t
    have h := congrArg (MvPolynomial.eval t) hD0
    dsimp only [D] at h
    rw [map_zero, map_sub, map_sub, map_sub, eval_aeval_subst, eval_aeval_subst, eval_aeval_subst] at h
    have ha1 : (fun i : Fin 7 => eval t (![0, X 1, X 2, 0, X 4, 0, 0] i)) = ![0, t 1, t 2, 0, t 4, 0, 0] := by
      funext i; fin_cases i <;> simp
    have ha2 : (fun i : Fin 7 => eval t (![0, 0, X 2, X 3, 0, 0, X 6] i)) = ![0, 0, t 2, t 3, 0, 0, t 6] := by
      funext i; fin_cases i <;> simp
    have ha3 : (fun i : Fin 7 => eval t (![0, 0, X 2, 0, X 4, X 5, X 6] i)) = ![0, 0, t 2, 0, t 4, t 5, t 6] := by
      funext i; fin_cases i <;> simp
    rw [ha1, ha2, ha3] at h
    linear_combination h
  have hQres_ev : ∀ a b c : K, eval ![0, 0, a, 0, b, 0, c] Q = 0 := fun a b c => by
    have := congrArg (MvPolynomial.eval ![0, 0, a, 0, b, 0, c]) hQres
    rw [map_zero] at this; unfold restrictF at this; rw [eval_aeval_subst] at this
    have hpt : (fun i : Fin 7 => eval ![0, 0, a, 0, b, 0, c]
        (if i ∈ ({0, 2, 4, 6} : Finset (Fin 7)) then (X i : MvPolynomial (Fin 7) K) else 0)) =
        ![0, 0, a, 0, b, 0, c] := by funext i; fin_cases i <;> simp
    rwa [hpt] at this
  -- Step 3: Exact difference identity from `h32` on `up 3`!
  -- `E₃ - E₂` is free of `z 4, z 6, z 7`. Comparing `z(t; x₂, x₃)` with `z(0, 0, t 2, t 3, t 4, t 6, t 6; x₂, x₃)`:
  have hdiff32 : ∀ (t : Fin 7 → K) (x₂ x₃ : K),
      eval t Q' - eval ![0, 0, t 2, t 3, t 4, t 6, t 6] Q' =
        β' * (eval ![0, 0, x₂, 0, (t 4 - γ * t 2 - α * x₂) / β, (t 5 - γ * t 3 - α * x₃) / β, (t 6 - γ * t 3 - α * x₃) / β] Q -
              eval ![0, 0, x₂, 0, (t 4 - γ * t 2 - α * x₂) / β, (t 6 - γ * t 3 - α * x₃) / β, (t 6 - γ * t 3 - α * x₃) / β] Q -
              eval ![0, 0, x₂, t 0, 0, 0, t 2] Q -
              eval ![0, 0, x₂, 0, (t 4 - γ * t 2 - α * x₂) / β, t 1, t 2] Q) := by
    intro t x₂ x₃
    set E := pairLinOp ℓ h Q Q' 3 - pairLinOp ℓ h Q Q' 2
    have h4n := notMem_vars_of_pderiv_eq_zero (h32 4 (by decide))
    have h6n := notMem_vars_of_pderiv_eq_zero (h32 6 (by decide))
    have h7n := notMem_vars_of_pderiv_eq_zero (h32 7 (by decide))
    let z : Fin 11 → K := ![0, 0, x₂, x₃, t 0, (t 4 - γ * t 2 - α * x₂) / β,
      (t 5 - γ * t 3 - α * x₃) / β, t 1, (t 6 - γ * t 3 - α * x₃) / β, t 2, t 3]
    let z' : Fin 11 → K := ![0, 0, x₂, x₃, 0, (t 4 - γ * t 2 - α * x₂) / β,
      (t 6 - γ * t 3 - α * x₃) / β, 0, (t 6 - γ * t 3 - α * x₃) / β, t 2, t 3]
    have hEeq : eval z E = eval z' E := by
      have e4 := O2ConjSInfra.eval_update_of_notMem_vars h4n z 0
      have e6 := O2ConjSInfra.eval_update_of_notMem_vars h6n (update z 4 0) ((t 6 - γ * t 3 - α * x₃) / β)
      have e7 := O2ConjSInfra.eval_update_of_notMem_vars h7n
        (update (update z 4 0) 6 ((t 6 - γ * t 3 - α * x₃) / β)) 0
      rw [← e4, ← e6, ← e7]
      congr 2; funext i; fin_cases i <;> simp [update, z, z']
    have hE_form : ∀ w : Fin 11 → K,
        eval w E = eval (fun i => eval w (upLin ℓ 3 i)) Q' -
          eval (fun i => eval w (upLin ℓ 2 i)) Q' +
          β' * (eval (fun i => eval w (X (loIdx 1 i))) Q -
                eval (fun i => eval w (X (loIdx 0 i))) Q) := fun w => by
      dsimp only [E]
      simp only [pairLinOp, upperLow, h, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.cons_val, map_zero, zero_mul, add_zero, map_sub, map_add, map_mul, eval_C,
        eval_aeval_subst]
      ring
    rw [hE_form z, hE_form z'] at hEeq
    -- `up 3` maps `z ↦ t` and `z' ↦ ![0, 0, t 2, t 3, t 4, t 6, t 6]`:
    have hu3z : (fun i : Fin 7 => eval z (upLin ℓ 3 i)) = t := by
      funext i; fin_cases i <;>
        simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z, mul_div_cancel₀ _ hβ]
    have hu3z' : (fun i : Fin 7 => eval z' (upLin ℓ 3 i)) = ![0, 0, t 2, t 3, t 4, t 6, t 6] := by
      funext i; fin_cases i <;>
        simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z', mul_div_cancel₀ _ hβ]
    -- `up 2` at `z` and `z'` BOTH evaluate to the SAME `q'(x₂₃, y₁₂₃, y₂₃₄)`!
    have hu2eq : eval (fun i => eval z (upLin ℓ 2 i)) Q' = eval (fun i => eval z' (upLin ℓ 2 i)) Q' := by
      have h1 := hQ'_up2 x₃ ((t 5 - γ * t 3 - α * x₃) / β) ((t 6 - γ * t 3 - α * x₃) / β) (t 3)
        (α * x₂ + β * ((t 4 - γ * t 2 - α * x₂) / β) + γ * ((t 6 - γ * t 3 - α * x₃) / β))
      have h2 := hQ'_up2 x₃ ((t 6 - γ * t 3 - α * x₃) / β) ((t 6 - γ * t 3 - α * x₃) / β) (t 3)
        (α * x₂ + β * ((t 4 - γ * t 2 - α * x₂) / β) + γ * ((t 6 - γ * t 3 - α * x₃) / β))
      have ha1 : (fun i : Fin 7 => eval z (upLin ℓ 2 i)) =
          ![x₃, (t 5 - γ * t 3 - α * x₃) / β, (t 6 - γ * t 3 - α * x₃) / β, t 3,
            α * x₂ + β * ((t 4 - γ * t 2 - α * x₂) / β) + γ * ((t 6 - γ * t 3 - α * x₃) / β),
            α * x₃ + β * ((t 5 - γ * t 3 - α * x₃) / β) + γ * t 3,
            α * x₃ + β * ((t 6 - γ * t 3 - α * x₃) / β) + γ * t 3] := by
        funext i; fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z]
      have ha2 : (fun i : Fin 7 => eval z' (upLin ℓ 2 i)) =
          ![x₃, (t 6 - γ * t 3 - α * x₃) / β, (t 6 - γ * t 3 - α * x₃) / β, t 3,
            α * x₂ + β * ((t 4 - γ * t 2 - α * x₂) / β) + γ * ((t 6 - γ * t 3 - α * x₃) / β),
            α * x₃ + β * ((t 6 - γ * t 3 - α * x₃) / β) + γ * t 3,
            α * x₃ + β * ((t 6 - γ * t 3 - α * x₃) / β) + γ * t 3] := by
        funext i; fin_cases i <;> simp [upLin, linLow, ℓ, upIdx, upperLow, loIdx, z']
      rw [ha1, ha2, h1, h2]
    rw [hu3z, hu3z', hu2eq] at hEeq
    -- Expand `Q(lo 1)` and `Q(lo 0)` at `z` and `z'` using `hQ_decomp`:
    have hl1z : (fun i : Fin 7 => eval z (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) =
        ![0, 0, x₂, t 0, (t 4 - γ * t 2 - α * x₂) / β, t 1, t 2] := by
      funext i; fin_cases i <;> simp [loIdx, z]
    have hl1z' : (fun i : Fin 7 => eval z' (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) =
        ![0, 0, x₂, 0, (t 4 - γ * t 2 - α * x₂) / β, 0, t 2] := by
      funext i; fin_cases i <;> simp [loIdx, z']
    have hl0z : (fun i : Fin 7 => eval z (X (loIdx 0 i) : MvPolynomial (Fin 11) K)) =
        ![0, 0, x₂, x₃, (t 4 - γ * t 2 - α * x₂) / β, (t 5 - γ * t 3 - α * x₃) / β, (t 6 - γ * t 3 - α * x₃) / β] := by
      funext i; fin_cases i <;> simp [loIdx, z]
    have hl0z' : (fun i : Fin 7 => eval z' (X (loIdx 0 i) : MvPolynomial (Fin 11) K)) =
        ![0, 0, x₂, x₃, (t 4 - γ * t 2 - α * x₂) / β, (t 6 - γ * t 3 - α * x₃) / β, (t 6 - γ * t 3 - α * x₃) / β] := by
      funext i; fin_cases i <;> simp [loIdx, z']
    rw [hl1z, hl1z', hl0z, hl0z', hQres_ev] at hEeq
    rw [hQ_decomp ![0, 0, x₂, t 0, (t 4 - γ * t 2 - α * x₂) / β, t 1, t 2],
      hQ_decomp ![0, 0, x₂, x₃, (t 4 - γ * t 2 - α * x₂) / β, (t 5 - γ * t 3 - α * x₃) / β, (t 6 - γ * t 3 - α * x₃) / β],
      hQ_decomp ![0, 0, x₂, x₃, (t 4 - γ * t 2 - α * x₂) / β, (t 6 - γ * t 3 - α * x₃) / β, (t 6 - γ * t 3 - α * x₃) / β]] at hEeq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, hQres_ev, zero_add] at hEeq
    linear_combination hEeq
  -- Step 4: Read off `P₃` free of `X₂`, `P₅` depends on `(X₂, X₄)` via `α X₂ + β X₄`, and mirror!
  have hP3_free2 : ∀ x₂ x₃ x₆ : K,
      eval ![0, 0, x₂, x₃, 0, 0, x₆] Q = eval ![0, 0, 0, x₃, 0, 0, x₆] Q := by
    intro x₂ x₃ x₆
    have h1 := hdiff32 ![x₃, 0, x₆, 0, 0, 0, 0] x₂ 0
    have h2 := hdiff32 ![x₃, 0, x₆, 0, 0, 0, 0] 0 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, sub_self, hQres_ev, zero_sub, sub_zero, mul_zero,
      zero_div] at h1 h2
    have hdiff : β' * (eval ![0, 0, x₂, x₃, 0, 0, x₆] Q - eval ![0, 0, 0, x₃, 0, 0, x₆] Q) = 0 := by
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hβ')
  have hP5_24 : ∀ x₂ x₄ x₅ x₆ : K,
      eval ![0, 0, x₂, 0, x₄, x₅, x₆] Q = eval ![0, 0, 0, 0, (α * x₂ + β * x₄) / β, x₅, x₆] Q := by
    intro x₂ x₄ x₅ x₆
    have h1 := hdiff32 ![0, x₅, x₆, 0, α * x₂ + β * x₄ + γ * x₆, 0, 0] x₂ 0
    have h2 := hdiff32 ![0, x₅, x₆, 0, α * x₂ + β * x₄ + γ * x₆, 0, 0] 0 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, sub_self, hQres_ev, zero_sub, sub_zero, mul_zero,
      zero_div] at h1 h2
    rw [show (α * x₂ + β * x₄ + γ * x₆ - γ * x₆ - α * x₂) / β = x₄ by field_simp [hβ]; ring] at h1
    rw [show (α * x₂ + β * x₄ + γ * x₆ - γ * x₆) / β = (α * x₂ + β * x₄) / β by ring] at h2
    have hdiff : β' * (eval ![0, 0, x₂, 0, x₄, x₅, x₆] Q -
        eval ![0, 0, 0, 0, (α * x₂ + β * x₄) / β, x₅, x₆] Q) = 0 := by
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hβ')
  -- Mirror of `hdiff32` via `rev7` (using `h01`, swapping `1 ↔ 3`, `4 ↔ 6`, `β ↔ γ`, `β' ↔ γ'`):
  have hdiff01 : ∀ (t : Fin 7 → K) (x₂ x₃ : K),
      eval ![t 0, t 3, t 2, t 1, t 6, t 5, t 4] Q' - eval ![0, t 3, t 2, 0, t 6, t 6, t 4] Q' =
        γ' * (eval ![0, 0, x₂, 0, (t 4 - β * t 2 - α * x₂) / γ, (t 5 - β * t 3 - α * x₃) / γ, (t 6 - β * t 3 - α * x₃) / γ] (rename rev7 Q) -
              eval ![0, 0, x₂, 0, (t 4 - β * t 2 - α * x₂) / γ, (t 6 - β * t 3 - α * x₃) / γ, (t 6 - β * t 3 - α * x₃) / γ] (rename rev7 Q) -
              eval ![0, 0, x₂, t 0, 0, 0, t 2] (rename rev7 Q) -
              eval ![0, 0, x₂, 0, (t 4 - β * t 2 - α * x₂) / γ, t 1, t 2] (rename rev7 Q)) := by
    intro t x₂ x₃
    set ℓ' : MvPolynomial (Fin 7) K := C α * X 2 + C γ * X 4 + C β * X 6
    set h' : Fin 7 → K := ![0, 0, α', 0, γ', 0, β']
    set E' := pairLinOp ℓ' h' (rename rev7 Q) (rename rev7 Q') 3 -
      pairLinOp ℓ' h' (rename rev7 Q) (rename rev7 Q') 2
    have h4n := notMem_vars_of_pderiv_eq_zero (h32_rev 4 (by decide))
    have h6n := notMem_vars_of_pderiv_eq_zero (h32_rev 6 (by decide))
    have h7n := notMem_vars_of_pderiv_eq_zero (h32_rev 7 (by decide))
    let z : Fin 11 → K := ![0, 0, x₂, x₃, t 0, (t 4 - β * t 2 - α * x₂) / γ,
      (t 5 - β * t 3 - α * x₃) / γ, t 1, (t 6 - β * t 3 - α * x₃) / γ, t 2, t 3]
    let z' : Fin 11 → K := ![0, 0, x₂, x₃, 0, (t 4 - β * t 2 - α * x₂) / γ,
      (t 6 - β * t 3 - α * x₃) / γ, 0, (t 6 - β * t 3 - α * x₃) / γ, t 2, t 3]
    have hEeq : eval z E' = eval z' E' := by
      have e4 := O2ConjSInfra.eval_update_of_notMem_vars h4n z 0
      have e6 := O2ConjSInfra.eval_update_of_notMem_vars h6n (update z 4 0) ((t 6 - β * t 3 - α * x₃) / γ)
      have e7 := O2ConjSInfra.eval_update_of_notMem_vars h7n
        (update (update z 4 0) 6 ((t 6 - β * t 3 - α * x₃) / γ)) 0
      rw [← e4, ← e6, ← e7]
      congr 2; funext i; fin_cases i <;> simp [update, z, z']
    have hE_form : ∀ w : Fin 11 → K,
        eval w E' = eval (fun i => eval w (upLin ℓ' 3 i)) (rename rev7 Q') -
          eval (fun i => eval w (upLin ℓ' 2 i)) (rename rev7 Q') +
          γ' * (eval (fun i => eval w (X (loIdx 1 i))) (rename rev7 Q) -
                eval (fun i => eval w (X (loIdx 0 i))) (rename rev7 Q)) := fun w => by
      dsimp only [E']
      simp only [pairLinOp, upperLow, h', Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.cons_val, map_zero, zero_mul, add_zero, map_sub, map_add, map_mul, eval_C,
        eval_aeval_subst]
      ring
    rw [hE_form z, hE_form z'] at hEeq
    have hu3z : (fun i : Fin 7 => eval z (upLin ℓ' 3 i)) = t := by
      funext i; fin_cases i <;>
        simp [upLin, linLow, ℓ', upIdx, upperLow, loIdx, z, mul_div_cancel₀ _ hγ]
    have hu3z' : (fun i : Fin 7 => eval z' (upLin ℓ' 3 i)) = ![0, 0, t 2, t 3, t 4, t 6, t 6] := by
      funext i; fin_cases i <;>
        simp [upLin, linLow, ℓ', upIdx, upperLow, loIdx, z', mul_div_cancel₀ _ hγ]
    have hu2eq : eval (fun i => eval z (upLin ℓ' 2 i)) (rename rev7 Q') =
        eval (fun i => eval z' (upLin ℓ' 2 i)) (rename rev7 Q') := by
      have h12' : aeval (upLin ℓ' 1) (rename rev7 Q') = aeval (upLin ℓ' 2) (rename rev7 Q') := by
        have h12_rev := congrArg (rename rev11) h12
        rw [rename_rev11_pairLinOp_faceq Q Q' 1, rename_rev11_pairLinOp_faceq Q Q' 2] at h12_rev
        simp only [pairLinOp, upperLow, rev4, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.cons_val, map_zero, zero_mul, add_zero] at h12_rev
        linear_combination -h12_rev
      -- On `up 2` for `ℓ'`, `z` and `z'` differ ONLY in `z 6 = x₁₃` (slot 1 of `up 2` and `y₁₃₄`),
      -- whereas `up 1` for `ℓ'` does NOT depend on `z 6` at all!
      -- Compare `z` and `z'` with `z 4 = z 7 = 0` (`z₀` and `z₀'`):
      let z₀ : Fin 11 → K := ![0, 0, x₂, x₃, 0, (t 4 - β * t 2 - α * x₂) / γ,
        (t 5 - β * t 3 - α * x₃) / γ, 0, (t 6 - β * t 3 - α * x₃) / γ, 0, t 3]
      let z₀' : Fin 11 → K := ![0, 0, x₂, x₃, 0, (t 4 - β * t 2 - α * x₂) / γ,
        (t 6 - β * t 3 - α * x₃) / γ, 0, (t 6 - β * t 3 - α * x₃) / γ, 0, t 3]
      have hz2 : (fun i : Fin 7 => eval z (upLin ℓ' 2 i)) = (fun i => eval z₀ (upLin ℓ' 2 i)) := by
        funext i; fin_cases i <;> simp [upLin, linLow, ℓ', upIdx, upperLow, loIdx, z, z₀]
      have hz2' : (fun i : Fin 7 => eval z' (upLin ℓ' 2 i)) = (fun i => eval z₀' (upLin ℓ' 2 i)) := by
        funext i; fin_cases i <;> simp [upLin, linLow, ℓ', upIdx, upperLow, loIdx, z', z₀']
      have hz1 : (fun i : Fin 7 => eval z₀ (upLin ℓ' 1 i)) = (fun i => eval z₀' (upLin ℓ' 1 i)) := by
        funext i; fin_cases i <;> simp [upLin, linLow, ℓ', upIdx, upperLow, loIdx, z₀, z₀']
      have e1 := congrArg (MvPolynomial.eval z₀) h12'
      have e2 := congrArg (MvPolynomial.eval z₀') h12'
      rw [eval_aeval_subst, eval_aeval_subst] at e1 e2
      rw [hz2, hz2', ← e1, ← e2, hz1]
    rw [hu3z, hu3z', hu2eq] at hEeq
    have hren : ∀ v : Fin 7 → K, eval v (rename rev7 Q') = eval ![v 0, v 3, v 2, v 1, v 6, v 5, v 4] Q' := fun v => by
      rw [eval_rename]; congr 2; funext i; fin_cases i <;> simp [rev7]
    have hrenQ : ∀ v : Fin 7 → K, eval v (rename rev7 Q) = eval ![v 0, v 3, v 2, v 1, v 6, v 5, v 4] Q := fun v => by
      rw [eval_rename]; congr 2; funext i; fin_cases i <;> simp [rev7]
    have hQrev_decomp : ∀ v : Fin 7 → K,
        eval v (rename rev7 Q) = eval ![0, v 1, v 2, 0, v 4, 0, 0] (rename rev7 Q) +
          eval ![0, 0, v 2, v 3, 0, 0, v 6] (rename rev7 Q) +
          eval ![0, 0, v 2, 0, v 4, v 5, v 6] (rename rev7 Q) := fun v => by
      rw [hrenQ, hQ_decomp, hrenQ, hrenQ, hrenQ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.cons_val]
      ring
    have hQrev_res : ∀ a b c : K, eval ![0, 0, a, 0, b, 0, c] (rename rev7 Q) = 0 := fun a b c => by
      rw [hrenQ]; simp [hQres_ev]
    rw [hren t, hren ![0, 0, t 2, t 3, t 4, t 6, t 6]] at hEeq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val] at hEeq
    have hl1z : (fun i : Fin 7 => eval z (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) =
        ![0, 0, x₂, t 0, (t 4 - β * t 2 - α * x₂) / γ, t 1, t 2] := by
      funext i; fin_cases i <;> simp [loIdx, z]
    have hl1z' : (fun i : Fin 7 => eval z' (X (loIdx 1 i) : MvPolynomial (Fin 11) K)) =
        ![0, 0, x₂, 0, (t 4 - β * t 2 - α * x₂) / γ, 0, t 2] := by
      funext i; fin_cases i <;> simp [loIdx, z']
    have hl0z : (fun i : Fin 7 => eval z (X (loIdx 0 i) : MvPolynomial (Fin 11) K)) =
        ![0, 0, x₂, x₃, (t 4 - β * t 2 - α * x₂) / γ, (t 5 - β * t 3 - α * x₃) / γ, (t 6 - β * t 3 - α * x₃) / γ] := by
      funext i; fin_cases i <;> simp [loIdx, z]
    have hl0z' : (fun i : Fin 7 => eval z' (X (loIdx 0 i) : MvPolynomial (Fin 11) K)) =
        ![0, 0, x₂, x₃, (t 4 - β * t 2 - α * x₂) / γ, (t 6 - β * t 3 - α * x₃) / γ, (t 6 - β * t 3 - α * x₃) / γ] := by
      funext i; fin_cases i <;> simp [loIdx, z']
    rw [hl1z, hl1z', hl0z, hl0z', hQrev_res] at hEeq
    rw [hQrev_decomp ![0, 0, x₂, t 0, (t 4 - β * t 2 - α * x₂) / γ, t 1, t 2],
      hQrev_decomp ![0, 0, x₂, x₃, (t 4 - β * t 2 - α * x₂) / γ, (t 5 - β * t 3 - α * x₃) / γ, (t 6 - β * t 3 - α * x₃) / γ],
      hQrev_decomp ![0, 0, x₂, x₃, (t 4 - β * t 2 - α * x₂) / γ, (t 6 - β * t 3 - α * x₃) / γ, (t 6 - β * t 3 - α * x₃) / γ]] at hEeq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, hQrev_res, zero_add] at hEeq
    linear_combination hEeq
  -- From `hdiff01`: `P₁` is free of `X₂` and `P₅` depends on `(X₂, X₆)` via `α X₂ + γ X₆`:
  have hP1_free2 : ∀ x₂ x₁ x₄ : K,
      eval ![0, x₁, x₂, 0, x₄, 0, 0] Q = eval ![0, x₁, 0, 0, x₄, 0, 0] Q := by
    intro x₂ x₁ x₄
    have h1 := hdiff01 ![x₁, 0, x₄, 0, 0, 0, 0] x₂ 0
    have h2 := hdiff01 ![x₁, 0, x₄, 0, 0, 0, 0] 0 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, sub_self, eval_rename, mul_zero, zero_sub, zero_div] at h1 h2
    have h0r : ∀ a b c : K, eval ((![0, 0, a, 0, b, 0, c] : Fin 7 → K) ∘ rev7) Q = 0 := fun a b c => by
      have : ((![0, 0, a, 0, b, 0, c] : Fin 7 → K) ∘ rev7) = ![0, 0, a, 0, c, 0, b] := by
        funext i; fin_cases i <;> simp [rev7]
      rw [this, hQres_ev]
    simp only [h0r, zero_sub, sub_zero] at h1 h2
    have hdiff : γ' * (eval ((![0, 0, x₂, x₁, 0, 0, x₄] : Fin 7 → K) ∘ rev7) Q -
        eval ((![0, 0, 0, x₁, 0, 0, x₄] : Fin 7 → K) ∘ rev7) Q) = 0 := by linear_combination h1 - h2
    have hsub := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hγ')
    have ha1 : ((![0, 0, x₂, x₁, 0, 0, x₄] : Fin 7 → K) ∘ rev7) = ![0, x₁, x₂, 0, x₄, 0, 0] := by
      funext i; fin_cases i <;> simp [rev7]
    have ha2 : ((![0, 0, 0, x₁, 0, 0, x₄] : Fin 7 → K) ∘ rev7) = ![0, x₁, 0, 0, x₄, 0, 0] := by
      funext i; fin_cases i <;> simp [rev7]
    rwa [ha1, ha2] at hsub
  have hP5_26 : ∀ x₂ x₄ x₅ x₆ : K,
      eval ![0, 0, x₂, 0, x₄, x₅, x₆] Q = eval ![0, 0, 0, 0, x₄, x₅, (α * x₂ + γ * x₆) / γ] Q := by
    intro x₂ x₄ x₅ x₆
    have h1 := hdiff01 ![0, x₅, x₄, 0, α * x₂ + γ * x₆ + β * x₄, 0, 0] x₂ 0
    have h2 := hdiff01 ![0, x₅, x₄, 0, α * x₂ + γ * x₆ + β * x₄, 0, 0] 0 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, sub_self, mul_zero, eval_rename, zero_div] at h1 h2
    have h0r : ∀ a b c : K, eval ((![0, 0, a, 0, b, 0, c] : Fin 7 → K) ∘ rev7) Q = 0 := fun a b c => by
      have : ((![0, 0, a, 0, b, 0, c] : Fin 7 → K) ∘ rev7) = ![0, 0, a, 0, c, 0, b] := by
        funext i; fin_cases i <;> simp [rev7]
      rw [this, hQres_ev]
    simp only [h0r, zero_sub, sub_zero] at h1 h2
    rw [show (α * x₂ + γ * x₆ + β * x₄ - β * x₄ - α * x₂) / γ = x₆ by field_simp [hγ]; ring] at h1
    rw [show (α * x₂ + γ * x₆ + β * x₄ - β * x₄) / γ = (α * x₂ + γ * x₆) / γ by ring] at h2
    have hdiff : γ' * (eval ((![0, 0, x₂, 0, x₆, x₅, x₄] : Fin 7 → K) ∘ rev7) Q -
        eval ((![0, 0, 0, 0, (α * x₂ + γ * x₆) / γ, x₅, x₄] : Fin 7 → K) ∘ rev7) Q) = 0 := by
      linear_combination h1 - h2
    have hsub := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hγ')
    have ha1 : ((![0, 0, x₂, 0, x₆, x₅, x₄] : Fin 7 → K) ∘ rev7) = ![0, 0, x₂, 0, x₄, x₅, x₆] := by
      funext i; fin_cases i <;> simp [rev7]
    have ha2 : ((![0, 0, 0, 0, (α * x₂ + γ * x₆) / γ, x₅, x₄] : Fin 7 → K) ∘ rev7) =
        ![0, 0, 0, 0, x₄, x₅, (α * x₂ + γ * x₆) / γ] := by funext i; fin_cases i <;> simp [rev7]
    rwa [ha1, ha2] at hsub
  -- Combine `hP5_24` and `hP5_26`: `P₅(x₂, x₄, x₅, x₆) = PiPoly(x₅, α x₂ + β x₄ + γ x₆)`!
  obtain ⟨PiPoly, hPi_eval, hPi_hom⟩ : ∃ PiPoly : MvPolynomial (Fin 2) K,
      (∀ C D : K, eval ![C, D] PiPoly = eval ![0, 0, 0, 0, 0, C, D / γ] Q) ∧
      PiPoly.IsHomogeneous n := by
    refine ⟨aeval ![0, 0, 0, 0, 0, X 0, C γ⁻¹ * X 1] Q, fun C D => ?_, ?_⟩
    · rw [eval_aeval_subst]; congr 2; funext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
    · rw [Q.as_sum, map_sum]
      refine IsHomogeneous.sum _ _ _ fun d hd => ?_
      have hdeg := hQhom (mem_support_iff.mp hd)
      rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_seven]
      simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
      by_cases hz : (0 : MvPolynomial (Fin 2) K) ^ d 0 * 0 ^ d 1 * 0 ^ d 2 * 0 ^ d 3 * 0 ^ d 4 = 0
      · convert isHomogeneous_zero (Fin 2) K n; linear_combination
          C (Q.coeff d) * X 0 ^ d 5 * (C γ⁻¹ * X 1) ^ d 6 * hz
      · have hd0 : d 0 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
        have hd1 : d 1 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
        have hd2 : d 2 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
        have hd3 : d 3 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
        have hd4 : d 4 = 0 := by by_contra h; exact hz (by simp [zero_pow h])
        have hsum : d 5 + d 6 = n := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_seven] at hdeg
          simp [hd0, hd1, hd2, hd3, hd4] at hdeg
          exact hdeg
        have h1 : C (Q.coeff d) * ((0 ^ d 0 * 0 ^ d 1 * 0 ^ d 2 * 0 ^ d 3 * 0 ^ d 4 *
            X 0 ^ d 5 * (C γ⁻¹ * X 1) ^ d 6 : MvPolynomial (Fin 2) K)) =
            C (Q.coeff d * γ⁻¹ ^ d 6) * (X 0 ^ d 5 * X 1 ^ d 6) := by
          simp only [hd0, hd1, hd2, hd3, hd4, pow_zero, mul_one, one_mul, mul_pow, map_mul, map_pow]
          ring
        convert (isHomogeneous_C (Fin 2) (Q.coeff d * γ⁻¹ ^ d 6)).mul
          ((show ((X 0 : MvPolynomial (Fin 2) K) ^ d 5).IsHomogeneous (d 5) by
            simpa using (isHomogeneous_X K (0 : Fin 2)).pow (d 5)).mul
           (show ((X 1 : MvPolynomial (Fin 2) K) ^ d 6).IsHomogeneous (d 6) by
            simpa using (isHomogeneous_X K (1 : Fin 2)).pow (d 6))) using 1
        omega
  have hP5_eq_Pi : ∀ x₂ x₄ x₅ x₆ : K,
      eval ![0, 0, x₂, 0, x₄, x₅, x₆] Q = eval ![x₅, α * x₂ + β * x₄ + γ * x₆] PiPoly := fun x₂ x₄ x₅ x₆ => by
    rw [hP5_24]
    have hstep : eval ![0, 0, 0, 0, (α * x₂ + β * x₄) / β, x₅, x₆] Q =
        eval ![0, 0, (α * x₂ + β * x₄) / α, 0, 0, x₅, x₆] Q := by
      rw [hP5_24 ((α * x₂ + β * x₄) / α) 0 x₅ x₆]
      congr 2; funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hα]
    rw [hstep, hP5_26, hPi_eval]
    congr 2; funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hα]
  have hPi_0 : ∀ D : K, eval ![0, D] PiPoly = 0 := fun D => by rw [hPi_eval, hQres_ev]
  -- Step 5: From `hdiff32` with `t 0 = t 1 = 0`, `PiPoly(s + u, v + γ s) - PiPoly(s, v + γ s) = PiPoly(u, v)`!
  have hPi_shift : ∀ u v s : K,
      eval ![s + u, v + γ * s] PiPoly - eval ![s, v + γ * s] PiPoly = eval ![u, v] PiPoly := by
    intro u v s
    have h1 := hdiff32 ![0, 0, 0, 0, v, β * u, 0] 0 (-β * s / α)
    have h2 := hdiff32 ![0, 0, 0, 0, v, β * u, 0] 0 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, mul_zero, sub_zero, zero_sub, zero_div, hQres_ev] at h1 h2
    simp only [hP5_eq_Pi] at h1 h2
    have ha1 : (β * u - α * (-β * s / α)) / β = s + u := by field_simp [hα, hβ]; ring
    have ha2 : -(α * (-β * s / α)) / β = s := by field_simp [hα, hβ]
    have ha3 : β * (v / β) + γ * (-(α * (-β * s / α)) / β) = v + γ * s := by
      rw [ha2]; field_simp [hβ]
    have ha4 : β * u / β = u := by field_simp [hβ]
    have ha5 : β * (v / β) = v := by field_simp [hβ]
    simp only [mul_zero, zero_add, add_zero, ha1, ha2, ha3, ha4, ha5, hPi_0] at h1 h2
    have hdiff : β' * (eval ![s + u, v + γ * s] PiPoly - eval ![s, v + γ * s] PiPoly - eval ![u, v] PiPoly) = 0 := by
      linear_combination h2 - h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hβ')
  -- Mirror shift: `PiPoly(s + u, v + β s) - PiPoly(s, v + β s) = PiPoly(u, v)`!
  have hPi_shift_β : ∀ u v s : K,
      eval ![s + u, v + β * s] PiPoly - eval ![s, v + β * s] PiPoly = eval ![u, v] PiPoly := by
    intro u v s
    have h1 := hdiff01 ![0, 0, 0, 0, v, γ * u, 0] 0 (-γ * s / α)
    have h2 := hdiff01 ![0, 0, 0, 0, v, γ * u, 0] 0 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, mul_zero, sub_zero, zero_sub, zero_div, eval_rename] at h1 h2
    have hrenP : ∀ a b c : K, eval ((![0, 0, 0, 0, a, b, c] : Fin 7 → K) ∘ rev7) Q =
        eval ![b, β * c + γ * a] PiPoly := fun a b c => by
      have : ((![0, 0, 0, 0, a, b, c] : Fin 7 → K) ∘ rev7) = ![0, 0, 0, 0, c, b, a] := by
        funext i; fin_cases i <;> simp [rev7]
      rw [this, hP5_eq_Pi]; congr 2; funext i; fin_cases i <;> simp
    simp only [hrenP] at h1 h2
    have ha1 : (γ * u - α * (-γ * s / α)) / γ = s + u := by field_simp [hα, hγ]; ring
    have ha2 : -(α * (-γ * s / α)) / γ = s := by field_simp [hα, hγ]
    have ha3 : β * (-(α * (-γ * s / α)) / γ) + γ * (v / γ) = v + β * s := by
      rw [ha2]; field_simp [hγ]; ring
    have ha4 : γ * u / γ = u := by field_simp [hγ]
    have ha5 : γ * (v / γ) = v := by field_simp [hγ]
    simp only [mul_zero, zero_add, add_zero, ha1, ha2, ha4, ha5, hPi_0] at h1 h2
    rw [add_comm (β * s) v] at h1
    have hdiff : γ' * (eval ![s + u, v + β * s] PiPoly - eval ![s, v + β * s] PiPoly - eval ![u, v] PiPoly) = 0 := by
      linear_combination h2 - h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hγ')
  -- Solve `Π` from `hPi_shift`: `Π = C c₅ * ((X 1 - C γ * X 0) ^ n - X 1 ^ n)`!
  have solve_Pi' : ∀ (μ : K) (_ : μ ≠ 0),
      (∀ u v s : K, eval ![s + u, v + μ * s] PiPoly - eval ![s, v + μ * s] PiPoly = eval ![u, v] PiPoly) →
      ∃ c : K, PiPoly = C c * ((X 1 - C μ * X 0) ^ n - X 1 ^ n) := fun μ hμ hsh => by
    have hpd0 : ∀ s D : K, eval ![s, D] (pderiv 0 PiPoly) = eval ![0, D - μ * s] (pderiv 0 PiPoly) := by
      intro s D
      have hpoly : aeval (![X 0 + C s, X 1] : Fin 2 → MvPolynomial (Fin 2) K) PiPoly =
          aeval ![X 0, X 1 - C (μ * s)] PiPoly + aeval ![C s, X 1] PiPoly := by
        refine MvPolynomial.funext fun y => ?_
        rw [map_add, eval_aeval_subst, eval_aeval_subst, eval_aeval_subst]
        have h1 : (fun i : Fin 2 => eval y (![X 0 + C s, X 1] i)) = ![y 0 + s, y 1] := by
          funext i; fin_cases i <;> simp
        have h2 : (fun i : Fin 2 => eval y (![X 0, X 1 - C (μ * s)] i)) = ![y 0, y 1 - μ * s] := by
          funext i; fin_cases i <;> simp
        have h3 : (fun i : Fin 2 => eval y (![C s, X 1] i)) = ![s, y 1] := by
          funext i; fin_cases i <;> simp
        rw [h1, h2, h3]
        have := hsh (y 0) (y 1 - μ * s) s
        rw [show s + y 0 = y 0 + s by ring, show y 1 - μ * s + μ * s = y 1 by ring] at this
        linear_combination this
      have hp := congrArg (fun p => eval ![0, D] (pderiv 0 p)) hpoly
      rw [map_add,
        pderiv_aeval_lin_fin2 0 1 0 _ (by simp) (by simp [pderiv_X_of_ne]),
        pderiv_aeval_lin_fin2 0 1 0 _ (by simp) (by simp [pderiv_X_of_ne]),
        pderiv_aeval_zero_face 0 _ (fun i => by fin_cases i <;> simp [pderiv_X_of_ne])] at hp
      simp only [map_one, one_mul, map_zero, zero_mul, add_zero, eval_aeval_subst] at hp
      have ha1 : (fun i : Fin 2 => eval ![0, D] (![X 0 + C s, X 1] i)) = ![s, D] := by
        funext i; fin_cases i <;> simp
      have ha2 : (fun i : Fin 2 => eval ![0, D] (![X 0, X 1 - C (μ * s)] i)) = ![0, D - μ * s] := by
        funext i; fin_cases i <;> simp
      rwa [ha1, ha2] at hp
    let a : K := eval ![0, 1] (pderiv 0 PiPoly)
    have hpd0_form : pderiv 0 PiPoly = C a * (X 1 - C μ * X 0) ^ (n - 1) := by
      refine MvPolynomial.funext fun y => ?_
      rw [show y = ![y 0, y 1] from by funext i; fin_cases i <;> rfl, hpd0 (y 0) (y 1)]
      have hhom1 : (pderiv 0 PiPoly).IsHomogeneous (n - 1) := isHomogeneous_pderiv hPi_hom 0
      have hsc := isHomogeneous_eval_smul hhom1 (y 1 - μ * y 0) ![0, 1]
      have hpt : (y 1 - μ * y 0) • (![0, 1] : Fin 2 → K) = ![0, y 1 - μ * y 0] := by
        funext i; fin_cases i <;> simp
      rw [hpt] at hsc
      rw [hsc]; simp [a]; ring
    refine ⟨-a / (n * μ), ?_⟩
    have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpd_diff : pderiv 0 (PiPoly - C (-a / (n * μ)) * ((X 1 - C μ * X 0) ^ n - X 1 ^ n)) = 0 := by
      rw [map_sub, hpd0_form, pderiv_C_mul, map_sub, pderiv_pow, pderiv_pow,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_zero]
      have hlin : pderiv 0 (X 1 - C μ * X 0 : MvPolynomial (Fin 2) K) = -C μ := by
        simp [map_sub, pderiv_C_mul, pderiv_X_of_ne]
      rw [hlin]
      have hC : C (-a / ((n : K) * μ)) * ((n : MvPolynomial (Fin 2) K) * (X 1 - C μ * X 0) ^ (n - 1) * -C μ) =
          C a * (X 1 - C μ * X 0) ^ (n - 1) := by
        have : (C (-a / ((n : K) * μ)) * (C (n : K) * -C μ) : MvPolynomial (Fin 2) K) = C a := by
          rw [← map_neg C μ, ← map_mul, ← map_mul]; congr 1; field_simp [hn0, hμ]
        rw [← map_natCast C n]; linear_combination (X 1 - C μ * X 0) ^ (n - 1) * this
      rw [hC, sub_self]
    have h0not' := notMem_vars_of_pderiv_eq_zero hpd_diff
    refine sub_eq_zero.mp (MvPolynomial.funext fun y => ?_)
    rw [map_zero, ← O2ConjSInfra.eval_update_of_notMem_vars h0not' y 0]
    have hu : update y 0 0 = ![0, y 1] := by funext i; fin_cases i <;> simp [update]
    rw [hu]; simp [hPi_0]
  obtain ⟨c₅, hPi_γ⟩ := solve_Pi' γ hγ hPi_shift
  obtain ⟨c₅', hPi_β⟩ := solve_Pi' β hβ hPi_shift_β
  -- Compare `pderiv 0` and `pderiv 0 (pderiv 0)` at `![0, 1]` to get `c₅ * (γ - β) = 0`:
  have hc₅_eq : c₅ = 0 ∨ γ = β := by
    have heq : (C c₅ * ((X 1 - C γ * X 0) ^ n - X 1 ^ n) : MvPolynomial (Fin 2) K) =
        C c₅' * ((X 1 - C β * X 0) ^ n - X 1 ^ n) := hPi_γ.symm.trans hPi_β
    have hd1_at := congrArg (fun p => eval ![0, 1] (pderiv 0 p)) heq
    have hd2_at := congrArg (fun p => eval ![0, 1] (pderiv 0 (pderiv 0 p))) heq
    have hdp1 : ∀ μ : K, pderiv 0 ((X 1 - C μ * X 0 : MvPolynomial (Fin 2) K) ^ n - X 1 ^ n) =
        -C ((n : K) * μ) * (X 1 - C μ * X 0) ^ (n - 1) := fun μ => by
      rw [map_sub, pderiv_pow, pderiv_pow, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_zero, sub_zero, show pderiv 0 (X 1 - C μ * X 0 : MvPolynomial (Fin 2) K) = -C μ by
          simp [map_sub, pderiv_C_mul, pderiv_X_of_ne],
        ← map_natCast C n, map_mul]
      ring
    have hdp2 : ∀ μ : K, pderiv 0 (pderiv 0 ((X 1 - C μ * X 0 : MvPolynomial (Fin 2) K) ^ n - X 1 ^ n)) =
        C ((n : K) * ((n - 1 : ℕ) : K) * μ ^ 2) * (X 1 - C μ * X 0) ^ (n - 2) := fun μ => by
      rw [hdp1, neg_mul, map_neg, pderiv_C_mul, pderiv_pow,
        show pderiv 0 (X 1 - C μ * X 0 : MvPolynomial (Fin 2) K) = -C μ by
          simp [map_sub, pderiv_C_mul, pderiv_X_of_ne],
        show n - 1 - 1 = n - 2 by omega,
        ← map_natCast C (n - 1), map_mul, map_mul, map_mul, map_pow]
      ring
    rw [pderiv_C_mul, pderiv_C_mul, hdp1, hdp1] at hd1_at
    rw [pderiv_C_mul, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul, hdp2, hdp2] at hd2_at
    simp only [map_mul, map_neg, eval_C, map_pow, map_sub, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, mul_zero, sub_zero, one_pow, mul_one] at hd1_at hd2_at
    have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : c₅ * γ = c₅' * β := by
      have : (n : K) * (c₅ * γ - c₅' * β) = 0 := by linear_combination -hd1_at
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hn0)
    have h2 : c₅ * γ ^ 2 = c₅' * β ^ 2 := by
      have : (n : K) * ((n - 1 : ℕ) : K) * (c₅ * γ ^ 2 - c₅' * β ^ 2) = 0 := by linear_combination hd2_at
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hn0 hn1))
    have hprod : c₅ * γ * (γ - β) = 0 := by linear_combination h2 - β * h1
    rcases mul_eq_zero.mp hprod with hcg | hgb
    · exact Or.inl ((mul_eq_zero.mp hcg).resolve_right hγ)
    · exact Or.inr (sub_eq_zero.mp hgb)
  -- Step 6: Express `Q'(t)` cleanly using `hdiff32` (at `x₂ = 0`, `x₃ = t 6 / α - γ t 3 / α`, so `s = x₂₃ = 0`!)
  -- and compare on `up 2` (`t 5 = α t 0 + β t 1 + γ t 3, t 6 = α t 0 + β t 2 + γ t 3`)!
  have hQ'_form : ∀ t : Fin 7 → K,
      eval t Q' = eval ![0, 0, t 2, t 3, t 4, t 6, t 6] Q' -
        β' * eval ![0, 0, 0, t 0, 0, 0, t 2] Q -
        β' * eval ![t 1, t 4] PiPoly +
        β' * eval ![(t 5 - t 6) / β, t 4 - γ * t 2] PiPoly := by
    intro t
    have h := hdiff32 t 0 ((t 6 - γ * t 3) / α)
    simp only [mul_zero, sub_zero, mul_div_cancel₀ _ hα, sub_self, zero_div] at h
    rw [hP5_eq_Pi, hP5_eq_Pi, hP5_eq_Pi, hP3_free2] at h
    have ha1 : (t 5 - γ * t 3 - (t 6 - γ * t 3)) / β = (t 5 - t 6) / β := by ring
    have ha2 : α * 0 + β * ((t 4 - γ * t 2) / β) + γ * 0 = t 4 - γ * t 2 := by field_simp [hβ]; ring
    have ha3 : α * 0 + β * ((t 4 - γ * t 2) / β) + γ * t 2 = t 4 := by field_simp [hβ]; ring
    rw [ha1, ha2, ha3, hPi_0, sub_zero] at h
    linear_combination h
  -- Also from `hdiff01` (at `t 0 = t 1 = 0, t 5 = t 6`): `Q'(0, 0, t 2, t 3, t 4, t 6, t 6) + γ' PiPoly(t 3, t 6)` is free of `t 3`!
  have hr_free3 : ∀ t2 t3 t4 t6 : K,
      eval ![0, 0, t2, t3, t4, t6, t6] Q' =
        eval ![0, 0, t2, 0, t4, t6, t6] Q' - γ' * eval ![t3, t6] PiPoly := by
    intro t2 t3 t4 t6
    have h1 := hdiff01 ![0, t3, t2, 0, t6, t6, t4] 0 (t4 / α)
    have h2 := hdiff01 ![0, 0, t2, 0, t6, t6, t4] 0 (t4 / α)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, mul_zero, sub_zero, mul_div_cancel₀ _ hα, sub_self,
      zero_div, eval_rename] at h1 h2
    have hrenP : ∀ a b c : K, eval ((![0, 0, 0, 0, a, b, c] : Fin 7 → K) ∘ rev7) Q =
        eval ![b, β * c + γ * a] PiPoly := fun a b c => by
      have : ((![0, 0, 0, 0, a, b, c] : Fin 7 → K) ∘ rev7) = ![0, 0, 0, 0, c, b, a] := by
        funext i; fin_cases i <;> simp [rev7]
      rw [this, hP5_eq_Pi]; congr 2; funext i; fin_cases i <;> simp
    have hren0 : ∀ a b c : K, eval ((![0, 0, a, 0, b, 0, c] : Fin 7 → K) ∘ rev7) Q = 0 := fun a b c => by
      have : ((![0, 0, a, 0, b, 0, c] : Fin 7 → K) ∘ rev7) = ![0, 0, a, 0, c, 0, b] := by
        funext i; fin_cases i <;> simp [rev7]
      rw [this, hQres_ev]
    simp only [hrenP, hren0] at h1 h2
    have ha : β * t2 + γ * ((t6 - β * t2) / γ) = t6 := by field_simp [hγ]; ring
    simp only [ha, hPi_0] at h1 h2
    linear_combination h1 - h2
  -- Now compare on `up 2` (`t 5 = α t 0 + β t 1 + γ t 3, t 6 = α t 0 + β t 2 + γ t 3`):
  -- First show `c₅ = 0`!
  have hc₅_zero : c₅ = 0 := by
    rcases hc₅_eq with h0 | hγβ
    · exact h0
    · -- Case `γ = β`: then `γ' = β'` (from `hrel : γ' * β = β' * γ` and `hβ : β ≠ 0`)!
      have hγ'β' : γ' = β' := mul_right_cancel₀ hβ (by rw [hrel, hγβ])
      -- Substitute `Q'_form` + `hr_free3` into `hQ'_up2` at `t 1 = 0, t 4 = β * t 2`:
      -- On `up 2` with `t 1 = 0, t 4 = β * t 2`, `t 5 = t 6 - β * t 2 = α t 0 + β t 3`:
      -- `q'(t 2, β t 2, Z) = r₀(t 2, β t 2, Z) - β' P₃(0, t 0, t 2) - β' PiPoly(t 3, Z) + β' PiPoly(-t 2, 0)` where `Z = α t 0 + β t 2 + β t 3`!
      -- Since `Π(C, D) = c₅ ((D - β C)^n - D^n)`:
      -- `-β' PiPoly(t 3, Z) = -β' c₅ ((Z - β t 3)^n - Z^n) = -β' c₅ ((α t 0 + β t 2)^n - Z^n)`!
      -- Rearranging: `(r₀ - q')(t 2, β t 2, Z) + β' c₅ Z^n = β' P₃(0, t 0, t 2) + β' c₅ (α t 0 + β t 2)^n - β' PiPoly(-t 2, 0)`!
      -- The RHS is FREE OF `t 3`! Since `Z = α t 0 + β t 2 + β t 3` and `β ≠ 0`, LHS is free of `Z`!
      -- Hence RHS is free of `t 0`! Evaluating at `t 0` vs `0` gives:
      -- `P₃(0, t 0, t 2) = -c₅ * ((α t 0 + β t 2)^n - (β t 2)^n)`!
      have hP3_c₅ : ∀ t0 : K, eval ![0, 0, 0, t0, 0, 0, 0] Q = -c₅ * (α * t0) ^ n := by
        intro t0
        have heq : ∀ t3 : K,
            eval ![0, 0, 0, 0, 0, α * t0 + β * t3, α * t0 + β * t3] Q' -
            eval ![0, 0, α * t0 + β * t3] q' + β' * c₅ * (α * t0 + β * t3) ^ n =
            β' * eval ![0, 0, 0, t0, 0, 0, 0] Q + β' * c₅ * (α * t0) ^ n := fun t3 => by
          have hup := hQ'_up2 t0 0 0 t3 0
          rw [hQ'_form, hr_free3] at hup
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.cons_val, mul_zero, add_zero, sub_zero, sub_self, zero_div,
            hPi_0, hγβ, hγ'β'] at hup
          rw [hPi_γ] at hup
          simp only [hγβ, map_mul, eval_C, map_sub, map_pow, eval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons] at hup
          rw [show α * t0 + β * t3 - β * t3 = α * t0 by ring] at hup
          linear_combination hup
        -- Compare `(t0, t3) = (t0, -α t0 / β)` and `(0, 0)` (both have `α t0 + β t3 = 0`!):
        have h1 := heq (-α * t0 / β)
        have h2 := heq 0
        rw [show α * t0 + β * (-α * t0 / β) = 0 by field_simp [hβ]; ring] at h1
        simp only [mul_zero, add_zero, zero_pow (by omega : n ≠ 0), hQres_ev] at h1 h2
        -- Wait: `h2` has `t0` on RHS too! Use `t0 = 0` in `heq` separately!
        have h0 : eval ![0, 0, 0, 0, 0, 0, 0] Q' - eval ![0, 0, 0] q' + β' * c₅ * 0 ^ n =
            β' * eval ![0, 0, 0, 0, 0, 0, 0] Q + β' * c₅ * (α * 0) ^ n := by
          have hup := hQ'_up2 0 0 0 0 0
          rw [hQ'_form, hr_free3] at hup
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.cons_val, mul_zero, add_zero, sub_zero, sub_self, zero_div,
            hPi_0, hγβ, hγ'β', zero_pow (by omega : n ≠ 0), hQres_ev] at hup ⊢
          linear_combination hup
        simp only [mul_zero, zero_pow (by omega : n ≠ 0), hQres_ev] at h0
        have hmul : β' * (eval ![0, 0, 0, t0, 0, 0, 0] Q + c₅ * (α * t0) ^ n) = 0 := by
          linear_combination h1.symm - h0.symm
        linear_combination (mul_eq_zero.mp hmul).resolve_left hβ'
      -- Now plug `t = ![1, 0, 0, 0, 0, 0, 0]` into `hQ'_form`!
      -- Since `Q'` is homogeneous of degree `n ≥ 2` and `Q'.degreeOf 0 ≤ 1`, `eval ![1, 0, 0, 0, 0, 0, 0] Q' = 0`!
      have hQ'10 : eval ![1, 0, 0, 0, 0, 0, 0] Q' = 0 := by
        rw [Q'.as_sum, map_sum]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hdeg := hQ'hom (mem_support_iff.mp hd)
        have hd0 : d 0 ≤ 1 := (monomial_le_degreeOf 0 hd).trans hQ'ma0
        rw [monomial_eq, map_mul, eval_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          map_prod, Fin.prod_univ_seven]
        simp only [map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, one_pow, one_mul]
        have hsum : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 = n := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_seven] at hdeg
          simpa using hdeg
        by_cases h1 : d 1 ≠ 0; · simp [zero_pow h1]
        by_cases h2 : d 2 ≠ 0; · simp [zero_pow h2]
        by_cases h3 : d 3 ≠ 0; · simp [zero_pow h3]
        by_cases h4 : d 4 ≠ 0; · simp [zero_pow h4]
        by_cases h5 : d 5 ≠ 0; · simp [zero_pow h5]
        by_cases h6 : d 6 ≠ 0; · simp [zero_pow h6]
        push_neg at h1 h2 h3 h4 h5 h6; omega
      have h1 := hQ'_form ![1, 0, 0, 0, 0, 0, 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.cons_val, mul_zero, sub_self, zero_div, hPi_0, sub_zero, add_zero,
        hQ'10, hP3_c₅ 1, mul_one] at h1
      have h00 : eval ![0, 0, 0, 0, 0, 0, 0] Q' = 0 := by
        simpa [show (![0, 0, 0, 0, 0, 0, 0] : Fin 7 → K) = 0 from by funext i; fin_cases i <;> rfl] using
          isHomogeneous_eval_zero hQ'hom (by omega)
      rw [h00] at h1
      have hmul : β' * (c₅ * α ^ n) = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hβ')).resolve_right (pow_ne_zero n hα)
  -- Step 7: Now `c₅ = 0` → `Π = 0` → `Q' = r₀(X₂, X₄, X₆) - β' P₃(X₀, X₂)`!
  have hPi_zero : PiPoly = 0 := by rw [hPi_γ, hc₅_zero, map_zero, zero_mul]
  have hQ'_simple : ∀ t : Fin 7 → K,
      eval t Q' = eval ![0, 0, t 2, 0, t 4, t 6, t 6] Q' - β' * eval ![0, 0, 0, t 0, 0, 0, t 2] Q := fun t => by
    rw [hQ'_form t, hr_free3, hPi_zero, map_zero, map_zero, map_zero]; ring
  -- On `up 2`, `eval ![t2, t4, Z] q' = eval ![0, 0, t2, 0, t4, Z, Z] Q' - β' * P₃(0, t0, t2)` where `Z = α t0 + β t2 + γ t3`!
  -- Varying `t3` changes `Z` freely while `t0, t2` are fixed, so `P₃(0, t0, t2)` is free of `t0` → `P₃ = 0`!
  have hP3_zero : ∀ t0 t2 : K, eval ![0, 0, 0, t0, 0, 0, t2] Q = 0 := by
    intro t0 t2
    have h1 := hQ'_up2 t0 0 t2 (-α * t0 / γ) 0
    have h2 := hQ'_up2 0 0 t2 0 0
    rw [hQ'_simple, hQ'_simple] at h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, mul_zero, add_zero, zero_add, hQres_ev] at h1 h2
    rw [show α * t0 + β * t2 + γ * (-α * t0 / γ) = β * t2 by field_simp [hγ]; ring] at h1
    have hmul : β' * eval ![0, 0, 0, t0, 0, 0, t2] Q = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.mp hmul).resolve_left hβ'
  -- Now `Q'(t) = eval ![0, 0, t 2, 0, t 4, t 6, t 6] Q'`!
  -- Wait: on `{X 5 = 0}`, `restrictF {2, 4, 6} Q' = 0` gives `Q'(0, 0, t 2, 0, t 4, 0, t 6) = 0`,
  -- AND by `hQ'_simple` with `hP3_zero`, `Q'(0, 0, t 2, 0, t 4, 0, t 6) = Q'(0, 0, t 2, 0, t 4, t 6, t 6)`!
  -- SO `Q' = 0` IMMEDIATELY!!
  have hQ'_zero : Q' = 0 := by
    refine MvPolynomial.funext fun t => ?_
    rw [map_zero, hQ'_simple t, hP3_zero, mul_zero, sub_zero]
    have h1 := hQ'_simple ![0, 0, t 2, 0, t 4, 0, t 6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val, hP3_zero, mul_zero, sub_zero] at h1
    rw [← h1]
    have := congrArg (MvPolynomial.eval ![0, 0, t 2, 0, t 4, 0, t 6]) hQ'res
    rw [map_zero] at this; unfold restrictF at this; rw [eval_aeval_subst] at this
    have hpt : (fun i : Fin 7 => eval ![0, 0, t 2, 0, t 4, 0, t 6]
        (if i ∈ ({2, 4, 6} : Finset (Fin 7)) then (X i : MvPolynomial (Fin 7) K) else 0)) =
        ![0, 0, t 2, 0, t 4, 0, t 6] := by funext i; fin_cases i <;> simp
    rwa [hpt] at this
  -- And `P₁ = 0` from `hdiff01` with `Q' = 0, PiPoly = 0`!
  have hP1_zero : ∀ t1 t4 : K, eval ![0, t1, 0, 0, t4, 0, 0] Q = 0 := by
    intro t1 t4
    have h := hdiff01 ![t1, 0, t4, 0, 0, 0, 0] 0 0
    simp only [hQ'_zero, map_zero, sub_self, mul_zero, zero_sub, zero_div, eval_rename,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val] at h
    have h0r : ∀ a b c : K, eval ((![0, 0, a, 0, b, 0, c] : Fin 7 → K) ∘ rev7) Q = 0 := fun a b c => by
      have : ((![0, 0, a, 0, b, 0, c] : Fin 7 → K) ∘ rev7) = ![0, 0, a, 0, c, 0, b] := by
        funext i; fin_cases i <;> simp [rev7]
      rw [this, hQres_ev]
    simp only [h0r, sub_zero, zero_sub] at h
    have ha : ((![0, 0, 0, t1, 0, 0, t4] : Fin 7 → K) ∘ rev7) = ![0, t1, 0, 0, t4, 0, 0] := by
      funext i; fin_cases i <;> simp [rev7]
    rw [ha] at h
    exact neg_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hγ')
  have hQ_zero : Q = 0 := by
    refine MvPolynomial.funext fun t => ?_
    rw [map_zero, hQ_decomp t, hP1_free2, hP3_free2, hP5_eq_Pi, hPi_zero, map_zero,
      hP1_zero, hP3_zero, add_zero, add_zero]
  exact ⟨hQ_zero, hQ'_zero⟩

/-! ## Theorem 91.5: Exclusion of Face-q and all Face types -/

/-- Face-q (`IsFaceQ`) is impossible for an irreducible full-support split rule. -/
theorem not_faceq [IsAlgClosed K] [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (hvars : R.vars = Finset.univ)
    (hGA : GenericAgree (evalP R)) (hsp : SplitLevel R) (D : SplitDatum R)
    (hfq : IsFaceQ R D) : False := by
  haveI : Infinite K := CharZero.infinite K
  obtain ⟨hlo2, hlo4, hlo6, hlo1, hlo3, hlo5, hup2, hup4, hup6, hup1, hup3, hup5⟩ := hfq
  obtain ⟨a₀, a₁, a₂, hγv, hPv, hPupv, _, ha3, ha4, hpj, hloIff, hupIff⟩ :=
    exists_generic_levelDatum hR hGA D 1 (by simp) one_ne_zero
  set a₃ := -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ
  set a₄ := -eval ![a₁, a₂, a₃, 0] (levelConst R) / eval ![a₁, a₂, a₃, 0] (levelPivot R)
  have hloS : slope (evalP R) (loPt a₀ a₁ a₂ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
  have hupS : slope (evalP R) (loPt a₁ a₂ a₃ 0) ≠ 0 := by rwa [slope_evalP_loPt hR]
  set Plo := trAt (loPt a₀ a₁ a₂ a₃) R
  set Pup := trAt (loPt a₁ a₂ a₃ a₄) R
  have hcons : FormalPairCons (solvedPS Plo) (solvedPS Pup) :=
    formalPairCons_of_levelDatum hR hGA hloS ha3 hupS ha4
  have hPlo0 : eval 0 Plo = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0
    rw [eval_zero_trAt hR, ha3]; exact eval_loPt_solve hR hloS
  have hPup0 : eval 0 Pup = 0 := by
    change eval (fun _ => (0 : K)) (trAt _ R) = 0
    rw [eval_zero_trAt hR, ha4]; exact eval_loPt_solve hR hupS
  have hPloA : eval 0 (pderiv 7 Plo) ≠ 0 := eval_pderiv7_trAt_loPt hR hPv
  have hPupA : eval 0 (pderiv 7 Pup) ≠ 0 := eval_pderiv7_trAt_loPt hR hPupv
  set α := -eval 0 (pderiv (2 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  set β := -eval 0 (pderiv (4 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  set γ := -eval 0 (pderiv (6 : Fin 7).castSucc Plo) / eval 0 (pderiv 7 Plo)
  set α' := -eval 0 (pderiv (2 : Fin 7).castSucc Pup) / eval 0 (pderiv 7 Pup)
  set β' := -eval 0 (pderiv (4 : Fin 7).castSucc Pup) / eval 0 (pderiv 7 Pup)
  set γ' := -eval 0 (pderiv (6 : Fin 7).castSucc Pup) / eval 0 (pderiv 7 Pup)
  have hα : α ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hloIff 2).mp hlo2)) hPloA
  have hβ : β ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hloIff 4).mp hlo4)) hPloA
  have hγ : γ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hloIff 6).mp hlo6)) hPloA
  have hβ' : β' ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hupIff 4).mp hup4)) hPupA
  have hγ' : γ' ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mt (hupIff 6).mp hup6)) hPupA
  have hlo0 : eval 0 (pderiv (0 : Fin 7).castSucc Plo) = 0 :=
    (hloIff 0).mpr (gLoPoly_zero_eq_zero hR hsp D.hγδ D.hPne)
  have hup0 : eval 0 (pderiv (0 : Fin 7).castSucc Pup) = 0 := by
    have h1 : eval 0 (pderiv 7 Plo) * eval 0 (pderiv (0 : Fin 7).castSucc Pup) =
        eval 0 (pderiv (1 : Fin 7).castSucc Plo) * eval 0 (pderiv (6 : Fin 7).castSucc Pup) := hpj.1
    have h1' : eval 0 (pderiv (1 : Fin 7).castSucc Plo) = 0 := (hloIff 1).mpr hlo1
    rw [h1', zero_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hPloA
  -- `γ' * β = β' * γ` from `hpj : PairJetOne (grad Plo 0) (grad Pup 0)` (`g 4 * h 6 = g 6 * h 4`):
  have hrel : γ' * β = β' * γ := by
    have h46 : eval 0 (pderiv (4 : Fin 7).castSucc Plo) * eval 0 (pderiv (6 : Fin 7).castSucc Pup) =
        eval 0 (pderiv (6 : Fin 7).castSucc Plo) * eval 0 (pderiv (4 : Fin 7).castSucc Pup) :=
      hpj.2.2.2.2.2.2.1
    dsimp only [β, γ, β', γ']
    field_simp [hPloA, hPupA]
    linear_combination h46
  have hlo_c1 : PowerSeries.coeff 1 (solvedPS Plo) = C α * X 2 + C β * X 4 + C γ * X 6 := by
    rw [coeff_one_solvedPS hPlo0 hPloA, Fin.sum_univ_seven]
    have h0 : constantCoeff (pderiv (0 : Fin 8) Plo) = 0 := by rw [← eval_zero]; exact hlo0
    have h1 : constantCoeff (pderiv (1 : Fin 8) Plo) = 0 := by rw [← eval_zero]; exact (hloIff 1).mpr hlo1
    have h3 : constantCoeff (pderiv (3 : Fin 8) Plo) = 0 := by rw [← eval_zero]; exact (hloIff 3).mpr hlo3
    have h5 : constantCoeff (pderiv (5 : Fin 8) Plo) = 0 := by rw [← eval_zero]; exact (hloIff 5).mpr hlo5
    simp [α, β, γ, h0, h1, h3, h5]
  have hup_c1 : PowerSeries.coeff 1 (solvedPS Pup) =
      ∑ v : Fin 7, C ((![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) v) * X v := by
    rw [coeff_one_solvedPS hPup0 hPupA]
    have h0 : constantCoeff (pderiv (0 : Fin 8) Pup) = 0 := by rw [← eval_zero]; exact hup0
    have h1 : constantCoeff (pderiv (1 : Fin 8) Pup) = 0 := by rw [← eval_zero]; exact (hupIff 1).mpr hup1
    have h3 : constantCoeff (pderiv (3 : Fin 8) Pup) = 0 := by rw [← eval_zero]; exact (hupIff 3).mpr hup3
    have h5 : constantCoeff (pderiv (5 : Fin 8) Pup) = 0 := by rw [← eval_zero]; exact (hupIff 5).mpr hup5
    refine Finset.sum_congr rfl fun v _ => ?_
    fin_cases v <;> simp [α', β', γ', h0, h1, h3, h5]
  obtain ⟨ht12, ht01, ht32⟩ := faceq_trunc_props (solvedPS Plo) (solvedPS Pup)
  have hrig : ∀ n : ℕ,
      PowerSeries.coeff n (solvedPS Plo) = PowerSeries.coeff n (psRestrictF {0, 2, 4, 6} (solvedPS Plo)) ∧
      PowerSeries.coeff n (solvedPS Pup) = PowerSeries.coeff n (psRestrictF {2, 4, 6} (solvedPS Pup)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n 2 with hlt | hn2
      · interval_cases n
        · constructor <;> simp [PowerSeries.coeff_zero_eq_constantCoeff,
            (isFormalRule_solvedPS hPlo0 hPloA).1, (isFormalRule_solvedPS hPup0 hPupA).1, psRestrictF]
        · constructor
          · simp only [psRestrictF, PowerSeries.coeff_mk, hlo_c1, map_add, map_mul, algHom_C, algebraMap_eq]
            simp [restrictF]
          · simp only [psRestrictF, PowerSeries.coeff_mk, hup_c1, map_sum, map_mul, algHom_C, algebraMap_eq]
            refine Finset.sum_congr rfl fun v _ => ?_
            fin_cases v <;> simp [restrictF]
      · set Q := PowerSeries.coeff n (solvedPS Plo) - PowerSeries.coeff n (psRestrictF {0, 2, 4, 6} (solvedPS Plo))
        set Q' := PowerSeries.coeff n (solvedPS Pup) - PowerSeries.coeff n (psRestrictF {2, 4, 6} (solvedPS Pup))
        have hfd : ∀ l : Fin 4,
            PowerSeries.coeff n (topPS (solvedPS Plo) (solvedPS Pup) l) -
            PowerSeries.coeff n (topPS (psRestrictF {0, 2, 4, 6} (solvedPS Plo))
              (psRestrictF {2, 4, 6} (solvedPS Pup)) l) =
            pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' l := fun l => by
          have h := first_deviation (isFormalRule_solvedPS hPlo0 hPloA) (isFormalRule_solvedPS hPup0 hPupA)
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPlo0 hPloA))
            (isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPup0 hPupA))
            hn2 (fun k hk => (ih k hk).1) (fun k hk => (ih k hk).2) hup_c1 l
          rwa [hlo_c1] at h
        have h12 : pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 1 =
            pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 2 := by
          rw [← hfd 1, ← hfd 2, hcons 1 2, ht12]
        have h01 : ∀ v ∈ ({1, 4, 7, 9} : Finset (Fin 11)),
            pderiv v (pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 0 -
              pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 1) = 0 := by
          intro v hv
          rw [← hfd 0, ← hfd 1, hcons 0 1]
          have : (PowerSeries.coeff n (topPS (solvedPS Plo) (solvedPS Pup) 1) -
              PowerSeries.coeff n (topPS (psRestrictF {0, 2, 4, 6} (solvedPS Plo))
                (psRestrictF {2, 4, 6} (solvedPS Pup)) 0)) -
              (PowerSeries.coeff n (topPS (solvedPS Plo) (solvedPS Pup) 1) -
              PowerSeries.coeff n (topPS (psRestrictF {0, 2, 4, 6} (solvedPS Plo))
                (psRestrictF {2, 4, 6} (solvedPS Pup)) 1)) =
              -(PowerSeries.coeff n (topPS (psRestrictF {0, 2, 4, 6} (solvedPS Plo))
                  (psRestrictF {2, 4, 6} (solvedPS Pup)) 0 -
                topPS (psRestrictF {0, 2, 4, 6} (solvedPS Plo))
                  (psRestrictF {2, 4, 6} (solvedPS Pup)) 1)) := by
            rw [map_sub]; ring
          rw [this, map_neg, ht01 n v hv, neg_zero]
        have h32 : ∀ v ∈ ({1, 4, 6, 7} : Finset (Fin 11)),
            pderiv v (pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 3 -
              pairLinOp (C α * X 2 + C β * X 4 + C γ * X 6) (![0, 0, α', 0, β', 0, γ'] : Fin 7 → K) Q Q' 2) = 0 := by
          intro v hv
          rw [← hfd 3, ← hfd 2, hcons 3 2]
          have : (PowerSeries.coeff n (topPS (solvedPS Plo) (solvedPS Pup) 2) -
              PowerSeries.coeff n (topPS (psRestrictF {0, 2, 4, 6} (solvedPS Plo))
                (psRestrictF {2, 4, 6} (solvedPS Pup)) 3)) -
              (PowerSeries.coeff n (topPS (solvedPS Plo) (solvedPS Pup) 2) -
              PowerSeries.coeff n (topPS (psRestrictF {0, 2, 4, 6} (solvedPS Plo))
                (psRestrictF {2, 4, 6} (solvedPS Pup)) 2)) =
              -(PowerSeries.coeff n (topPS (psRestrictF {0, 2, 4, 6} (solvedPS Plo))
                  (psRestrictF {2, 4, 6} (solvedPS Pup)) 3 -
                topPS (psRestrictF {0, 2, 4, 6} (solvedPS Plo))
                  (psRestrictF {2, 4, 6} (solvedPS Pup)) 2)) := by
            rw [map_sub]; ring
          rw [this, map_neg, ht32 n v hv, neg_zero]
        have hQhom : Q.IsHomogeneous n :=
          ((isFormalRule_solvedPS hPlo0 hPloA).2 n).sub
            ((isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPlo0 hPloA)).2 n)
        have hQ'hom : Q'.IsHomogeneous n :=
          ((isFormalRule_solvedPS hPup0 hPupA).2 n).sub
            ((isFormalRule_psRestrictF _ (isFormalRule_solvedPS hPup0 hPupA)).2 n)
        have hres_idem : ∀ (F : Finset (Fin 7)) (p : MvPolynomial (Fin 7) K),
            restrictF F (restrictF F p) = restrictF F p := fun F p => by
          have hcomp : (restrictF (K := K) F).comp (restrictF F) = restrictF F := by
            apply MvPolynomial.algHom_ext; intro i
            by_cases hi : i ∈ F <;> simp [restrictF, hi]
          exact AlgHom.congr_fun hcomp p
        have hQres : restrictF {0, 2, 4, 6} Q = 0 := by
          dsimp only [Q]; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub, hres_idem, sub_self]
        have hQ'res : restrictF {2, 4, 6} Q' = 0 := by
          dsimp only [Q']; simp only [psRestrictF, PowerSeries.coeff_mk, map_sub, hres_idem, sub_self]
        have hQ'ma0 : Q'.degreeOf 0 ≤ 1 := by
          have hmin : ∀ k < n, PowerSeries.coeff k (solvedPS Pup - psRestrictF {2, 4, 6} (solvedPS Pup)) = 0 := by
            intro k hk; rw [map_sub, sub_eq_zero]; exact (ih k hk).2
          have hcomp := (compat_solvedPS_sub_restrict (polyMA_trAt _ R) hPup0 hPupA {2, 4, 6} hmin).1
          have h0 := hcomp 0 (by decide)
          rwa [map_sub] at h0
        have ⟨hQ0, hQ'0⟩ := faceq_kernel_zero hα hβ hγ hβ' hγ' hrel hn2 hQhom hQ'hom hQres hQ'res
          hQ'ma0 h12 h01 h32
        exact ⟨sub_eq_zero.mp hQ0, sub_eq_zero.mp hQ'0⟩
  -- `solvedPS Pup` misses `X 0`: contradiction by Lemma 90.3 (4)!
  have hmiss : ∀ k : ℕ, (0 : Fin 7) ∉ (PowerSeries.coeff k (solvedPS Pup)).vars := fun k => by
    rw [(hrig k).2]
    simp only [psRestrictF, PowerSeries.coeff_mk, restrictF]
    refine notMem_vars_aeval (σ := Fin 7) (K := K) fun l _ => ?_
    fin_cases l <;> simp
  exact false_of_solvedPS_missing_var hR hIrr hvars (x₀ := O2MainConditional.loPt a₁ a₂ a₃ a₄)
    (by rw [ha4]; exact eval_loPt_solve hR hupS)
    (by rw [← grad_trAt_zero hR (O2MainConditional.loPt a₁ a₂ a₃ a₄) 7]; exact hPupA)
    (v := 0) hmiss

/-- **Theorem 91.5 (face type)**: none of the three face types (`IsFaceP`, `IsFaceQ`, `IsFaceR`)
can occur for an irreducible full-support split multiaffine rule with `GenericAgree (evalP R)`. -/
theorem not_face [IsAlgClosed K] [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (hvars : R.vars = Finset.univ)
    (hGA : GenericAgree (evalP R)) (hsp : SplitLevel R) (D : SplitDatum R)
    (hface : IsFaceP R D ∨ IsFaceQ R D ∨ IsFaceR R D) : False := by
  rcases hface with hfp | hfq | hfr
  · exact not_facep hR hIrr hvars hGA hsp D hfp
  · exact not_faceq hR hIrr hvars hGA hsp D hfq
  · exact not_facer hR hIrr hvars hGA hsp D hfr

end
end IntegrableSystems.CubeType.O2ResidualRReg
