module

public import IntegrableSystems.Classification.O2DirectPhase2.AntipodalPairBase
public import IntegrableSystems.Classification.O2DirectPhase2.Edge2PairStep12
public import IntegrableSystems.Classification.CubeTypeCornerReversal

/-!
# Phase 2 (`O2-ANTI-PAIR`, Steps 1–3): Lie Symmetries & Common Möbius Normal Form

Pure-kernel, chart-free Lie-symmetry alignment for `AntipodalPairRankLE2`:

1. **Antipodal Lie symmetries (`anti_U_dvd`)**: for each antipodal pair `k : Fin 4` with
   `(i, j) = antiPair k`, the Wronskian derivation
   `U_k(F) = evalX i wX_k * ∂_i F - evalX j wY_k * ∂_j F` satisfies `U_k(P) = L_k · P`, so
   `P ∣ U_k(P)`, and both `wX_k ≠ 0` and `wY_k ≠ 0` (`natDegree ≤ 2`).
2. **Upper-cube ratio descent (`upper_ratio_depends_only_on_x7`)**: via corner reversal
   `CornerReversal.rev_regular` + `eq_zero_of_generic_left_inverse` +
   `exists_vars_subset_of_pderivFrac_eq_zero`, any ratio `G / H` agreeing across the four upper
   cubes `C4..C7` descends to a univariate rational function of `X_7` modulo `P`.
3. **4-cube Lie point symmetries (`anti_V0_exists`, `anti_V0_rev_exists`, `anti_Vmix_exists`)**:
   - `U_0` on `C0..C3` propagates to `V_0 = W_0^y(X_4) ∂_4 + W_0^y(X_5) ∂_5 + W_0^y(X_6) ∂_6 - φ(X_7) ∂_7`
     with `φ : Polynomial K`, `φ.natDegree ≤ 2`, and `P ∣ V_0(P)`.
   - Applying `revPoly` yields `V_0^rev` on `{0, 1, 2, 3}`.
   - Lie commutators `[V_0, U_k]` and `[V_0^rev, U_k]` align `W_0^y ∝ W_1^y ∝ W_2^y ∝ W_3^y ∝ φ`
     and `W_0^x ∝ W_1^x ∝ W_2^x ∝ W_3^x ∝ ψ`.
   - The derivation `D = ∑_{u=5..10} W_y(x_u) ∂_u` propagates `V_0` from `C0..C3` to `C4..C7`,
     yielding `V_mix = W_y(X_1) ∂_1 + W_y(X_2) ∂_2 + W_y(X_3) ∂_3 - η(X_7) ∂_7`, whose commutator
     `[V_mix, U_1]` proves `W_x ∝ W_y` (100% `GenericAgree`-invariant, ZERO `flip_1`!).
4. **Common Möbius normal form (`anti_uniform_normal`)**: one common `β ∈ GL₂(K)` reduces
   `cubePull P (fun _ ↦ β)` to either **Case P** (parabolic: `A_k = c_k X_{i_k} + X_{j_k}`,
   `B_k = 1`, with `P' ∣ (∂_4 + ∂_5 + ∂_6 - c_0 ∂_7) P'`) or **Case H** (hyperbolic:
   `A_k / B_k = X_{i_k} X_{j_k}^{±1}`, with `P' ∣ V_0^H(P')` and `P' ∣ V_0^{H,rev}(P')`).

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open O2MainConditional O2SepIrr O2Thm5Statement O2ListLevelTwist CornerReversal HomRedFactor
  ConjE WeightPropagation RatDominance

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Antipodal pairs, univariate polynomial embedding `evalX`, and `U_k` -/

/-- Ordered antipodal pairs `(i_k, j_k)` on the 3-cube:
`0 ↦ (0, 7)`, `1 ↦ (1, 6)`, `2 ↦ (2, 5)`, `3 ↦ (3, 4)`. -/
def antiPair : Fin 4 → Fin 8 × Fin 8 :=
  ![(0, 7), (1, 6), (2, 5), (3, 4)]

theorem antiPair_ne (k : Fin 4) : (antiPair k).1 ≠ (antiPair k).2 := by
  fin_cases k <;> decide

theorem antiSlots_eq_pair (k : Fin 4) : antiSlots k = {(antiPair k).1, (antiPair k).2} := by
  fin_cases k <;> decide

/-- Evaluate a univariate polynomial `p : Polynomial K` at `X v : MvPolynomial (Fin 8) K`. -/
def evalX (v : Fin 8) (p : Polynomial K) : MvPolynomial (Fin 8) K :=
  Polynomial.aeval (X v : MvPolynomial (Fin 8) K) p

/-- Project `F : MvPolynomial (Fin 8) K` onto the univariate polynomial ring in `X v`. -/
def projX (v : Fin 8) (F : MvPolynomial (Fin 8) K) : Polynomial K :=
  MvPolynomial.aeval (fun i : Fin 8 ↦ if i = v then Polynomial.X else 0) F

theorem evalX_zero (v : Fin 8) : evalX v (0 : Polynomial K) = 0 := map_zero _
theorem evalX_one (v : Fin 8) : evalX v (1 : Polynomial K) = 1 := map_one _
theorem evalX_C (v : Fin 8) (a : K) : evalX v (Polynomial.C a) = C a := by simp [evalX]
theorem evalX_X (v : Fin 8) : evalX v (Polynomial.X : Polynomial K) = X v := by simp [evalX]
theorem evalX_add (v : Fin 8) (p q : Polynomial K) :
    evalX v (p + q) = evalX v p + evalX v q := map_add _ _ _
theorem evalX_sub (v : Fin 8) (p q : Polynomial K) :
    evalX v (p - q) = evalX v p - evalX v q := map_sub _ _ _
theorem evalX_mul (v : Fin 8) (p q : Polynomial K) :
    evalX v (p * q) = evalX v p * evalX v q := map_mul _ _ _

theorem projX_evalX (v : Fin 8) (p : Polynomial K) : projX v (evalX v p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalX_add, projX, map_add] at *; rw [hp, hq]
  | monomial n a =>
    simp only [evalX, projX, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      map_mul, aeval_C, map_pow, aeval_X, ↓reduceIte, Polynomial.algebraMap_eq,
      Polynomial.C_mul_X_pow_eq_monomial]

theorem evalX_injective (v : Fin 8) : Function.Injective (evalX (K := K) v) :=
  Function.LeftInverse.injective (projX_evalX v)

theorem evalX_eq_zero_iff (v : Fin 8) (p : Polynomial K) : evalX v p = 0 ↔ p = 0 := by
  rw [← evalX_zero v]; exact (evalX_injective v).eq_iff

theorem aeval_evalX {F : Type*} [CommRing F] [Algebra K F] (f : Fin 8 → F) (v : Fin 8)
    (p : Polynomial K) :
    MvPolynomial.aeval f (evalX v p) = Polynomial.aeval (f v) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalX_add, map_add, hp, hq]
  | monomial n a =>
    simp only [evalX, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      map_mul, aeval_C, map_pow, aeval_X]

theorem eval_evalX (f : Fin 8 → K) (v : Fin 8) (p : Polynomial K) :
    MvPolynomial.eval f (evalX v p) = p.eval (f v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalX_add, map_add, Polynomial.eval_add, hp, hq]
  | monomial n a =>
    simp only [evalX, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      map_mul, eval_C, map_pow, eval_X, Polynomial.eval_monomial]

theorem revPoly_evalX (v : Fin 8) (p : Polynomial K) :
    revPoly (evalX v p) = evalX v.rev p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalX_add, revPoly, map_add] at *; rw [hp, hq]
  | monomial n a =>
    simp only [evalX, revPoly, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      map_mul, rename_C, map_pow, rename_X]

theorem vars_evalX_subset (v : Fin 8) (p : Polynomial K) : (evalX v p).vars ⊆ {v} := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [evalX_add]; exact (vars_add_subset _ _).trans (union_subset hp hq)
  | monomial n a =>
    simp only [evalX, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    refine (vars_mul _ _).trans (union_subset (by simp) ?_)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]; exact (vars_mul _ _).trans (union_subset ih (by simp [vars_X]))

theorem evalX_projX [Infinite K] {v : Fin 8} {F : MvPolynomial (Fin 8) K}
    (hF : F.vars ⊆ {v}) : evalX v (projX v F) = F := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_evalX, projX]
  have hpe : (MvPolynomial.aeval (fun i : Fin 8 ↦ if i = v then (Polynomial.X : Polynomial K) else 0) F).eval (z v) =
      MvPolynomial.eval (fun i : Fin 8 ↦ if i = v then z v else 0) F := by
    clear hF
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]
      split_ifs <;> simp
  rw [hpe]
  exact eval_congr_vars fun i hi ↦ by
    have : i = v := Finset.mem_singleton.mp (hF hi)
    simp [this]

theorem coeff_evalX (v : Fin 8) (p : Polynomial K) (m : Fin 8 →₀ ℕ) :
    (evalX v p).coeff m = if m = Finsupp.single v (m v) then p.coeff (m v) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalX_add, MvPolynomial.coeff_add, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial n a =>
    have hpow : (X v : MvPolynomial (Fin 8) K) ^ n = monomial (Finsupp.single v n) 1 := by
      induction n with
      | zero => simp [monomial_zero']
      | succ n ih =>
        rw [pow_succ, ih, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    simp only [evalX, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, hpow,
      C_mul_monomial, mul_one, coeff_monomial, Polynomial.coeff_monomial]
    by_cases h1 : m = Finsupp.single v (m v)
    · rw [if_pos h1]
      by_cases hn : n = m v
      · subst hn; simp [h1.symm]
      · have hne : Finsupp.single v n ≠ m := fun heq ↦ hn (by
          have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f v) heq; simpa using this)
        simp [hne, Ne.symm hne, hn, Ne.symm hn]
    · have hne : Finsupp.single v n ≠ m := by
        intro heq; apply h1
        have hmv : m v = n := by have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f v) heq; simpa using this.symm
        rw [hmv, ← heq]
      simp [h1, hne, Ne.symm hne]

theorem degreeOf_evalX_self (v : Fin 8) (p : Polynomial K) :
    (evalX v p).degreeOf v = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp [evalX_zero]
  · refine le_antisymm ?_ ?_
    · rw [degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      have hnz := mem_support_iff.mp hm
      rw [coeff_evalX] at hnz
      split_ifs at hnz with h1
      · exact Polynomial.le_natDegree_of_ne_zero hnz
      · exact absurd rfl hnz
    · have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      have hmem : Finsupp.single v p.natDegree ∈ (evalX v p).support := by
        rw [mem_support_iff, coeff_evalX]; simp [Finsupp.single_eq_same, hp]
      have hle := Finset.le_sup (f := fun e : Fin 8 →₀ ℕ ↦ e v) hmem
      simpa [degreeOf_eq_sup] using hle

theorem degreeOf_evalX_of_ne {u v : Fin 8} (huv : u ≠ v) (p : Polynomial K) :
    (evalX v p).degreeOf u = 0 := by
  by_contra h
  exact huv (Finset.mem_singleton.mp (vars_evalX_subset v p (mem_vars_iff_degreeOf_ne_zero.mpr h)))

theorem pderiv_evalX_self (v : Fin 8) (p : Polynomial K) :
    pderiv v (evalX v p) = evalX v (Polynomial.derivative p) := by
  have hpow : ∀ n : ℕ, pderiv v ((X v : MvPolynomial (Fin 8) K) ^ n) = C (n : K) * X v ^ (n - 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      cases n with
      | zero => simp
      | succ m =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, pderiv_X_self, mul_one, ih]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
        rw [pow_succ]; ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalX_add, map_add, hp, hq]
  | monomial n a =>
    simp only [evalX, Polynomial.aeval_monomial, Polynomial.derivative_monomial,
      MvPolynomial.algebraMap_eq, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero,
      hpow, map_mul, map_natCast]
    ring

theorem pderiv_evalX_of_ne {u v : Fin 8} (huv : u ≠ v) (p : Polynomial K) :
    pderiv u (evalX v p) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun h ↦ huv (Finset.mem_singleton.mp (vars_evalX_subset v p h))

/-- `Polynomial.derivative` proportionality criterion: if `p * q' = q * p'` with `p ≠ 0`, then
over `CharZero K` the polynomial `q` is a `K`-scalar multiple of `p` (`∃ c : K, q = C c * p`)
whenever `p.natDegree ≤ 2` and `q.natDegree ≤ 2` (in fact for any polynomials!). -/
theorem poly_prop_of_wronsk_zero [CharZero K] {p q : Polynomial K} (hp : p ≠ 0)
    (hw : p * Polynomial.derivative q = q * Polynomial.derivative p) :
    ∃ c : K, q = Polynomial.C c * p := by
  -- Proof by strong induction on `p.natDegree + q.natDegree`? Even simpler: divide in `Polynomial K`
  -- using `EuclideanDomain`! Actually, look at the leading term: `deg q ≤ deg p`? No, compare
  -- `p * q' = q * p'` directly on `RatFunc K`? Wait: over `CharZero K`, `q = c * p` holds by
  -- induction on `p.natDegree`? No: `deg(p) * lc(p) * lc(q) = deg(q) * lc(q) * lc(p)` gives
  -- `p.natDegree = q.natDegree` (if `q ≠ 0`), then subtract `(lc q / lc p) * p`!
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  · -- Compare leading coefficients of `p * q' = q * p'`:
    -- If `p.natDegree = 0`: `p' = 0`, so `p * q' = 0 ⇒ q' = 0 ⇒ q` is constant!
    -- Otherwise: `p.natDegree = q.natDegree`, let `r := q - C (lc q / lc p) * p`,
    -- then `p * r' = r * p'` with `r.natDegree < q.natDegree`, so `r = 0`!
    have hdeg_eq : p.natDegree = q.natDegree := by
      by_contra hne
      by_cases hp0 : p.natDegree = 0
      · have hdp : Polynomial.derivative p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C]
        rw [hdp, mul_zero] at hw
        have hdq : Polynomial.derivative q = 0 := (mul_eq_zero.mp hw).resolve_left hp
        have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hdq
        omega
      · by_cases hq0 : q.natDegree = 0
        · have hdq : Polynomial.derivative q = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.derivative_C]
          rw [hdq, mul_zero] at hw
          have hdp : Polynomial.derivative p = 0 := (mul_eq_zero.mp hw.symm).resolve_left hq
          have hp0' : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hdp
          omega
        · have hdp_ne : Polynomial.derivative p ≠ 0 := fun h ↦
            hp0 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
          have hdq_ne : Polynomial.derivative q ≠ 0 := fun h ↦
            hq0 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
          have hlc := congrArg Polynomial.leadingCoeff hw
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
            Polynomial.leadingCoeff_derivative, Polynomial.leadingCoeff_derivative] at hlc
          have hsub : (p.leadingCoeff * q.leadingCoeff) * ((q.natDegree : K) - (p.natDegree : K)) = 0 := by
            linear_combination hlc
          have hcast : (q.natDegree : K) = (p.natDegree : K) := sub_eq_zero.mp
            ((mul_eq_zero.mp hsub).resolve_left
              (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (Polynomial.leadingCoeff_ne_zero.mpr hq)))
          exact hne (Nat.cast_injective hcast).symm
    let c := q.leadingCoeff / p.leadingCoeff
    let r := q - Polynomial.C c * p
    have hrw : p * Polynomial.derivative r = r * Polynomial.derivative p := by
      dsimp only [r]
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul]
      linear_combination hw
    have hr0 : r = 0 := by
      by_contra hr_ne
      -- Same leading-coeff comparison gives `r.natDegree = p.natDegree`!
      have hrdeg_lt : r.natDegree < p.natDegree ∨ p.natDegree = 0 := by
        by_cases hp0 : p.natDegree = 0
        · exact Or.inr hp0
        · left
          refine lt_of_le_of_ne ?_ ?_
          · exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg_eq.symm.le
              ((Polynomial.natDegree_C_mul_le _ _)))
          · intro heq
            have hcoeff : r.coeff p.natDegree = 0 := by
              dsimp only [r, c]
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff,
                hdeg_eq, ← Polynomial.leadingCoeff, div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hp),
                sub_self]
            exact Polynomial.leadingCoeff_ne_zero.mpr hr_ne (by rw [Polynomial.leadingCoeff, heq, hcoeff])
      rcases hrdeg_lt with hlt | hp0
      · by_cases hr_deg0 : r.natDegree = 0
        · have hdr : Polynomial.derivative r = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg0, Polynomial.derivative_C]
          rw [hdr, mul_zero] at hrw
          have hdp : Polynomial.derivative p = 0 := (mul_eq_zero.mp hrw.symm).resolve_left hr_ne
          have hp0' : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hdp
          omega
        · have hlc := congrArg Polynomial.leadingCoeff hrw
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
            Polynomial.leadingCoeff_derivative, Polynomial.leadingCoeff_derivative] at hlc
          have hsub : (p.leadingCoeff * r.leadingCoeff) * ((r.natDegree : K) - (p.natDegree : K)) = 0 := by
            linear_combination hlc
          have hcast : (r.natDegree : K) = (p.natDegree : K) := sub_eq_zero.mp
            ((mul_eq_zero.mp hsub).resolve_left
              (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (Polynomial.leadingCoeff_ne_zero.mpr hr_ne)))
          have : r.natDegree = p.natDegree := Nat.cast_injective hcast
          omega
      · have hq0 : q.natDegree = 0 := hdeg_eq ▸ hp0
        have hp_eq := Polynomial.eq_C_of_natDegree_eq_zero hp0
        have hq_eq := Polynomial.eq_C_of_natDegree_eq_zero hq0
        apply hr_ne
        dsimp only [r, c]
        rw [hp_eq, hq_eq, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_C,
          ← Polynomial.C_mul, div_mul_cancel₀ _ (by
            intro h0; exact hp (by rw [hp_eq, h0, map_zero])), sub_self]
    exact ⟨c, sub_eq_zero.mp hr0⟩

/-- Two-variable Wronskian polynomials `(wX_k, wY_k)` of an antipodal pair `(A_k, B_k)`:
`evalX (antiPair k).1 wX_k = ∂_{j_k} A_k · B_k - A_k · ∂_{j_k} B_k` and
`evalX (antiPair k).2 wY_k = ∂_{i_k} A_k · B_k - A_k · ∂_{i_k} B_k`. -/
def antiWX (k : Fin 4) (A B : Fin 4 → MvPolynomial (Fin 8) K) : Polynomial K :=
  projX (antiPair k).1 (pderiv (antiPair k).2 (A k) * B k - A k * pderiv (antiPair k).2 (B k))

def antiWY (k : Fin 4) (A B : Fin 4 → MvPolynomial (Fin 8) K) : Polynomial K :=
  projX (antiPair k).2 (pderiv (antiPair k).1 (A k) * B k - A k * pderiv (antiPair k).1 (B k))

theorem evalX_antiWX [CharZero K] {A B : Fin 4 → MvPolynomial (Fin 8) K} (k : Fin 4)
    (hMA : PolyMA (A k) ∧ PolyMA (B k))
    (hvars : (A k).vars ⊆ antiSlots k ∧ (B k).vars ⊆ antiSlots k) :
    evalX (antiPair k).1 (antiWX k A B) =
      pderiv (antiPair k).2 (A k) * B k - A k * pderiv (antiPair k).2 (B k) := by
  let i := (antiPair k).1; let j := (antiPair k).2
  have hsub : (pderiv j (A k) * B k - A k * pderiv j (B k)).vars ⊆ {i} := by
    have hj_not : j ∉ (pderiv j (A k) * B k - A k * pderiv j (B k)).vars := by
      apply notMem_vars_of_pderiv_eq_zero
      have hA2 : pderiv j (pderiv j (A k)) = 0 :=
        pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hMA.1 j))
      have hB2 : pderiv j (pderiv j (B k)) = 0 :=
        pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hMA.2 j))
      simp only [map_sub, Derivation.leibniz, smul_eq_mul, hA2, hB2, mul_zero, zero_add, add_zero]
      ring
    intro v hv
    have hsub_ij : (pderiv j (A k) * B k - A k * pderiv j (B k)).vars ⊆ {i, j} := by
      have h1 : (pderiv j (A k)).vars ⊆ {i, j} := by
        rw [← antiSlots_eq_pair k]; exact (vars_pderiv_subset j _).trans hvars.1
      have h2 : (pderiv j (B k)).vars ⊆ {i, j} := by
        rw [← antiSlots_eq_pair k]; exact (vars_pderiv_subset j _).trans hvars.2
      have hA' : (A k).vars ⊆ {i, j} := by rw [← antiSlots_eq_pair k]; exact hvars.1
      have hB' : (B k).vars ⊆ {i, j} := by rw [← antiSlots_eq_pair k]; exact hvars.2
      have hsub_s : (pderiv j (A k) * B k - A k * pderiv j (B k)).vars ⊆
          (pderiv j (A k) * B k).vars ∪ (A k * pderiv j (B k)).vars := by
        rw [sub_eq_add_neg]; exact (vars_add_subset _ _).trans (by rw [vars_neg])
      exact hsub_s.trans (union_subset
        ((vars_mul _ _).trans (union_subset h1 hB'))
        ((vars_mul _ _).trans (union_subset hA' h2)))
    have hv' := hsub_ij hv
    simp only [mem_insert, mem_singleton] at hv' ⊢
    exact hv'.resolve_right fun h ↦ hj_not (h ▸ hv)
  exact evalX_projX hsub

theorem evalX_antiWY [CharZero K] {A B : Fin 4 → MvPolynomial (Fin 8) K} (k : Fin 4)
    (hMA : PolyMA (A k) ∧ PolyMA (B k))
    (hvars : (A k).vars ⊆ antiSlots k ∧ (B k).vars ⊆ antiSlots k) :
    evalX (antiPair k).2 (antiWY k A B) =
      pderiv (antiPair k).1 (A k) * B k - A k * pderiv (antiPair k).1 (B k) := by
  let i := (antiPair k).1; let j := (antiPair k).2
  have hsub : (pderiv i (A k) * B k - A k * pderiv i (B k)).vars ⊆ {j} := by
    have hi_not : i ∉ (pderiv i (A k) * B k - A k * pderiv i (B k)).vars := by
      apply notMem_vars_of_pderiv_eq_zero
      have hA2 : pderiv i (pderiv i (A k)) = 0 :=
        pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hMA.1 i))
      have hB2 : pderiv i (pderiv i (B k)) = 0 :=
        pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hMA.2 i))
      simp only [map_sub, Derivation.leibniz, smul_eq_mul, hA2, hB2, mul_zero, zero_add, add_zero]
      ring
    intro v hv
    have hsub_ij : (pderiv i (A k) * B k - A k * pderiv i (B k)).vars ⊆ {i, j} := by
      have h1 : (pderiv i (A k)).vars ⊆ {i, j} := by
        rw [← antiSlots_eq_pair k]; exact (vars_pderiv_subset i _).trans hvars.1
      have h2 : (pderiv i (B k)).vars ⊆ {i, j} := by
        rw [← antiSlots_eq_pair k]; exact (vars_pderiv_subset i _).trans hvars.2
      have hA' : (A k).vars ⊆ {i, j} := by rw [← antiSlots_eq_pair k]; exact hvars.1
      have hB' : (B k).vars ⊆ {i, j} := by rw [← antiSlots_eq_pair k]; exact hvars.2
      have hsub_s : (pderiv i (A k) * B k - A k * pderiv i (B k)).vars ⊆
          (pderiv i (A k) * B k).vars ∪ (A k * pderiv i (B k)).vars := by
        rw [sub_eq_add_neg]; exact (vars_add_subset _ _).trans (by rw [vars_neg])
      exact hsub_s.trans (union_subset
        ((vars_mul _ _).trans (union_subset h1 hB'))
        ((vars_mul _ _).trans (union_subset hA' h2)))
    have hv' := hsub_ij hv
    simp only [mem_insert, mem_singleton] at hv' ⊢
    exact hv'.resolve_left fun h ↦ hi_not (h ▸ hv)
  exact evalX_projX hsub

theorem natDegree_antiWX_le_two [CharZero K] {A B : Fin 4 → MvPolynomial (Fin 8) K} (k : Fin 4)
    (hMA : PolyMA (A k) ∧ PolyMA (B k))
    (hvars : (A k).vars ⊆ antiSlots k ∧ (B k).vars ⊆ antiSlots k) :
    (antiWX k A B).natDegree ≤ 2 := by
  rw [← degreeOf_evalX_self (antiPair k).1, evalX_antiWX k hMA hvars]
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le _ _ _).trans
      (Nat.add_le_add ((degreeOf_pderiv_le_self _ _ _).trans (hMA.1 _)) (hMA.2 _))
  · exact (degreeOf_mul_le _ _ _).trans
      (Nat.add_le_add (hMA.1 _) ((degreeOf_pderiv_le_self _ _ _).trans (hMA.2 _)))

theorem natDegree_antiWY_le_two [CharZero K] {A B : Fin 4 → MvPolynomial (Fin 8) K} (k : Fin 4)
    (hMA : PolyMA (A k) ∧ PolyMA (B k))
    (hvars : (A k).vars ⊆ antiSlots k ∧ (B k).vars ⊆ antiSlots k) :
    (antiWY k A B).natDegree ≤ 2 := by
  rw [← degreeOf_evalX_self (antiPair k).2, evalX_antiWY k hMA hvars]
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le _ _ _).trans
      (Nat.add_le_add ((degreeOf_pderiv_le_self _ _ _).trans (hMA.1 _)) (hMA.2 _))
  · exact (degreeOf_mul_le _ _ _).trans
      (Nat.add_le_add (hMA.1 _) ((degreeOf_pderiv_le_self _ _ _).trans (hMA.2 _)))

/-- **Step 1 (Antipodal Lie symmetry `U_k`)**: for every `k : Fin 4`,
`evalX i wX_k * ∂_i P - evalX j wY_k * ∂_j P = L_k * P`, so `P ∣ U_k(P)`. -/
theorem anti_U_eq_mul [CharZero K] {Q : MvPolynomial (Fin 4) K}
    {A B : Fin 4 → MvPolynomial (Fin 8) K}
    (hAB : ∀ m : Fin 4, PolyMA (A m) ∧ PolyMA (B m))
    (hvars : ∀ m : Fin 4, (A m).vars ⊆ antiSlots m ∧ (B m).vars ⊆ antiSlots m)
    (k : Fin 4) :
    let i := (antiPair k).1
    let j := (antiPair k).2
    let P := eval4Hom Q A B
    let L := pderiv i (B k) * pderiv j (A k) - pderiv j (B k) * pderiv i (A k)
    evalX i (antiWX k A B) * pderiv i P - evalX j (antiWY k A B) * pderiv j P = L * P := by
  classical
  intro i j P L
  rw [evalX_antiWX k (hAB k) (hvars k), evalX_antiWY k (hAB k) (hvars k)]
  set wX := pderiv j (A k) * B k - A k * pderiv j (B k)
  set wY := pderiv i (A k) * B k - A k * pderiv i (B k)
  let U : MvPolynomial (Fin 8) K → MvPolynomial (Fin 8) K := fun F ↦ wX * pderiv i F - wY * pderiv j F
  have hU_add : ∀ F G, U (F + G) = U F + U G := fun F G ↦ by
    dsimp only [U]; simp only [map_add]; ring
  have hU_mul : ∀ F G, U (F * G) = U F * G + F * U G := fun F G ↦ by
    dsimp only [U]; simp only [Derivation.leibniz, smul_eq_mul]; ring
  have hU_C : ∀ c : K, U (C c) = 0 := fun c ↦ by dsimp only [U]; simp [pderiv_C]
  have hU_sum : ∀ (s : Finset (Finset (Fin 4))) (f : Finset (Fin 4) → MvPolynomial (Fin 8) K),
      U (∑ S ∈ s, f S) = ∑ S ∈ s, U (f S) := by
    intro s f; induction s using Finset.induction_on with
    | empty => dsimp only [U]; simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hU_add, ih]
  have hU_Ak : U (A k) = L * A k := by dsimp only [U, wX, wY, L]; ring
  have hU_Bk : U (B k) = L * B k := by dsimp only [U, wX, wY, L]; ring
  have hU_other : ∀ m : Fin 4, m ≠ k → U (A m) = 0 ∧ U (B m) = 0 := fun m hmk ↦ by
    have hdisj := antiSlots_pairwise_disjoint m k hmk
    have hi_in : i ∈ antiSlots k := by rw [antiSlots_eq_pair]; simp [i]
    have hj_in : j ∈ antiSlots k := by rw [antiSlots_eq_pair]; simp [j]
    have hi_notA : i ∉ (A m).vars := fun h ↦ Finset.disjoint_left.mp hdisj ((hvars m).1 h) hi_in
    have hj_notA : j ∉ (A m).vars := fun h ↦ Finset.disjoint_left.mp hdisj ((hvars m).1 h) hj_in
    have hi_notB : i ∉ (B m).vars := fun h ↦ Finset.disjoint_left.mp hdisj ((hvars m).2 h) hi_in
    have hj_notB : j ∉ (B m).vars := fun h ↦ Finset.disjoint_left.mp hdisj ((hvars m).2 h) hj_in
    constructor <;> (dsimp only [U]; rw [pderiv_eq_zero_of_notMem_vars (by assumption),
      pderiv_eq_zero_of_notMem_vars (by assumption)]; ring)
  have hU_prod_zero : ∀ (T : Finset (Fin 4)) (F : Fin 4 → MvPolynomial (Fin 8) K),
      (∀ m ∈ T, U (F m) = 0) → U (∏ m ∈ T, F m) = 0 := by
    intro T F hF; induction T using Finset.induction_on with
    | empty => dsimp only [U]; simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, hU_mul, hF a (mem_insert_self _ _),
        ih (fun m hm ↦ hF m (mem_insert_of_mem hm))]; ring
  change U (eval4Hom Q A B) = L * eval4Hom Q A B
  rw [eval4Hom, hU_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hU_mul, hU_mul, hU_C, zero_mul, zero_add]
  by_cases hkS : k ∈ S
  · have hA_er : U (∏ m ∈ S.erase k, A m) = 0 :=
      hU_prod_zero _ _ fun m hm ↦ (hU_other m (Finset.ne_of_mem_erase hm)).1
    have hB_c : U (∏ m ∈ Sᶜ, B m) = 0 :=
      hU_prod_zero _ _ fun m hm ↦ (hU_other m (fun h ↦ Finset.mem_compl.mp hm (h ▸ hkS))).2
    rw [← Finset.mul_prod_erase S A hkS, hU_mul, hU_Ak, hA_er, hB_c]; ring
  · have hkc : k ∈ Sᶜ := Finset.mem_compl.mpr hkS
    have hA_s : U (∏ m ∈ S, A m) = 0 :=
      hU_prod_zero _ _ fun m hm ↦ (hU_other m (fun h ↦ hkS (h ▸ hm))).1
    have hB_er : U (∏ m ∈ Sᶜ.erase k, B m) = 0 :=
      hU_prod_zero _ _ fun m hm ↦ (hU_other m (Finset.ne_of_mem_erase hm)).2
    rw [← Finset.mul_prod_erase Sᶜ B hkc, hU_mul, hU_Bk, hA_s, hB_er]; ring

theorem anti_U_dvd [CharZero K] {Q : MvPolynomial (Fin 4) K}
    {A B : Fin 4 → MvPolynomial (Fin 8) K}
    (hAB : ∀ m : Fin 4, PolyMA (A m) ∧ PolyMA (B m))
    (hvars : ∀ m : Fin 4, (A m).vars ⊆ antiSlots m ∧ (B m).vars ⊆ antiSlots m)
    (k : Fin 4) :
    eval4Hom Q A B ∣
      evalX (antiPair k).1 (antiWX k A B) * pderiv (antiPair k).1 (eval4Hom Q A B) -
        evalX (antiPair k).2 (antiWY k A B) * pderiv (antiPair k).2 (eval4Hom Q A B) :=
  ⟨_, by rw [anti_U_eq_mul hAB hvars k, mul_comm]⟩

/-- Nonvanishing of both Wronskian polynomials `antiWX k A B` and `antiWY k A B` whenever
`P = eval4Hom Q A B` is irreducible, full-support, and multi-affine. -/
theorem anti_wX_wY_ne_zero [CharZero K] {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K}
    {A B : Fin 4 → MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvarsP : P.vars = Finset.univ)
    (hAB : ∀ m : Fin 4, PolyMA (A m) ∧ PolyMA (B m))
    (hvars : ∀ m : Fin 4, (A m).vars ⊆ antiSlots m ∧ (B m).vars ⊆ antiSlots m)
    (hP : P = eval4Hom Q A B) (k : Fin 4) :
    antiWX k A B ≠ 0 ∧ antiWY k A B ≠ 0 := by
  classical
  let i := (antiPair k).1; let j := (antiPair k).2
  have hij : i ≠ j := antiPair_ne k
  have hP_ne_div_pd : ∀ v : Fin 8, ¬ P ∣ pderiv v P := fun v ⟨U, hU⟩ ↦ by
    have hpd_ne : pderiv v P ≠ 0 := fun h0 ↦
      notMem_vars_of_pderiv_eq_zero h0 (by rw [hvarsP]; exact mem_univ v)
    have hU0 : U ≠ 0 := fun h0 ↦ hpd_ne (by rw [hU, h0, mul_zero])
    have hd := congrArg (degreeOf v) hU
    rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hd
    have hpd0 : (pderiv v P).degreeOf v = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hMA v)))
    have hPv : P.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvarsP]; exact mem_univ v)
    omega
  have hP_ne_div_evalX : ∀ (v : Fin 8) (p : Polynomial K), p ≠ 0 → ¬ P ∣ evalX v p := fun v p hp ⟨U, hU⟩ ↦ by
    obtain ⟨w, hw⟩ : ∃ w : Fin 8, w ≠ v := by
      fin_cases v <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩;
        exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    have hev_ne : evalX v p ≠ 0 := mt (evalX_eq_zero_iff v p).mp hp
    have hU0 : U ≠ 0 := fun h0 ↦ hev_ne (by rw [hU, h0, mul_zero])
    have hd := congrArg (degreeOf w) hU
    rw [degreeOf_mul_eq_add hirr.ne_zero hU0, degreeOf_evalX_of_ne hw] at hd
    have hPw : P.degreeOf w ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvarsP]; exact mem_univ w)
    omega
  have hU_dvd : P ∣ evalX i (antiWX k A B) * pderiv i P - evalX j (antiWY k A B) * pderiv j P := by
    rw [hP]; exact anti_U_dvd hAB hvars k
  have hiff : antiWX k A B = 0 ↔ antiWY k A B = 0 := by
    constructor
    · intro hX; by_contra hY
      rw [hX, evalX_zero, zero_mul, zero_sub] at hU_dvd
      have hdvd : P ∣ evalX j (antiWY k A B) * pderiv j P := dvd_neg.mp hU_dvd
      rcases hirr.prime.dvd_or_dvd hdvd with h1 | h2
      · exact hP_ne_div_evalX j _ hY h1
      · exact hP_ne_div_pd j h2
    · intro hY; by_contra hX
      rw [hY, evalX_zero, zero_mul, sub_zero] at hU_dvd
      rcases hirr.prime.dvd_or_dvd hU_dvd with h1 | h2
      · exact hP_ne_div_evalX i _ hX h1
      · exact hP_ne_div_pd i h2
  -- Now prove it's impossible for BOTH `antiWX = 0` and `antiWY = 0`!
  suffices hnot : ¬ (antiWX k A B = 0 ∧ antiWY k A B = 0) by
    exact ⟨fun hX ↦ hnot ⟨hX, hiff.mp hX⟩, fun hY ↦ hnot ⟨hiff.mpr hY, hY⟩⟩
  rintro ⟨hX, hY⟩
  have hWX0 : pderiv j (A k) * B k - A k * pderiv j (B k) = 0 := by
    rw [← evalX_antiWX k (hAB k) (hvars k), hX, evalX_zero]
  have hWY0 : pderiv i (A k) * B k - A k * pderiv i (B k) = 0 := by
    rw [← evalX_antiWY k (hAB k) (hvars k), hY, evalX_zero]
  -- Then `A k` and `B k` are `K`-proportional!
  have hdep : ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ C α * A k + C β * B k = 0 := by
    by_cases hB0 : B k = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hB0]⟩
    · -- In `RatF (Fin 8) K`, `pderivFrac u (toRat (A k) / toRat (B k)) = 0` for EVERY `u : Fin 8`!
      have hpd_all : ∀ u : Fin 8, pderivFrac u (toRat (A k) / toRat (B k)) = 0 := fun u ↦ by
        rw [pderivFrac_div_toRat u (A k) (B k) hB0]
        suffices hnum : pderiv u (A k) * B k - A k * pderiv u (B k) = 0 by
          rw [← toRat_mul, ← toRat_mul, ← toRat_sub, hnum, toRat_zero, zero_div]
        by_cases hui : u = i
        · subst hui; exact hWY0
        · by_cases huj : u = j
          · subst huj; exact hWX0
          · have hnotA : u ∉ (A k).vars := fun h ↦ by
              have := (hvars k).1 h; rw [antiSlots_eq_pair] at this
              simp only [mem_insert, mem_singleton] at this
              exact this.elim hui huj
            have hnotB : u ∉ (B k).vars := fun h ↦ by
              have := (hvars k).2 h; rw [antiSlots_eq_pair] at this
              simp only [mem_insert, mem_singleton] at this
              exact this.elim hui huj
            rw [pderiv_eq_zero_of_notMem_vars hnotA, pderiv_eq_zero_of_notMem_vars hnotB]; ring
      obtain ⟨N, D, hD0, -, hNv, hDv, hND⟩ :=
        exists_vars_subset_of_pderivFrac_eq_zero (S := (∅ : Finset (Fin 8))) (fun u _ ↦ hpd_all u)
      have hN_C : N = C (N.coeff 0) := eq_C_of_vars_empty (Finset.subset_empty.mp hNv)
      have hD_C : D = C (D.coeff 0) := eq_C_of_vars_empty (Finset.subset_empty.mp hDv)
      have hD_c0 : D.coeff 0 ≠ 0 := fun h ↦ hD0 (by rw [hD_C, h, map_zero])
      have hcross : toRat (A k * C (D.coeff 0)) = toRat (C (N.coeff 0) * B k) := by
        rw [toRat_mul, toRat_mul, ← hD_C, ← hN_C]
        have h1 := (div_eq_div_iff (toRat_ne_zero_iff.mpr hB0) (toRat_ne_zero_iff.mpr hD0)).mp hND
        linear_combination h1
      have hpoly := toRat_injective hcross
      exact ⟨D.coeff 0, -(N.coeff 0), Or.inl hD_c0, by simp only [map_neg]; linear_combination hpoly⟩
  -- If `C α * A k + C β * B k = 0` with `(α, β) ≠ (0, 0)`, then `A k` or `B k` divides `P`,
  -- AND `P = H * R` with `H.vars ⊆ antiSlots k` and `R.vars ⊆ (antiSlots k)ᶜ`, contradicting `hirr` + `hvarsP`!
  obtain ⟨α, β, hαβ, hrel⟩ := hdep
  have hvars_prod : ∀ (T : Finset (Fin 4)) (f : Fin 4 → MvPolynomial (Fin 8) K),
      (∏ m ∈ T, f m).vars ⊆ T.biUnion (fun m ↦ (f m).vars) := by
    intro T f; induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.biUnion_insert]
      exact Finset.Subset.trans (vars_mul _ _) (Finset.union_subset_union_right ih)
  have hfac : ∃ (H R : MvPolynomial (Fin 8) K), H.vars ⊆ antiSlots k ∧
      (∀ v ∈ antiSlots k, v ∉ R.vars) ∧ P = H * R := by
    rcases hαβ with hα | hβ
    · have hAk : A k = C (-β * α⁻¹) * B k := by
        have h1 := congrArg (C α⁻¹ * ·) hrel
        simp only [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hα, map_one, one_mul, mul_zero] at h1
        have h2 : A k = -(C (α⁻¹ * β) * B k) := by linear_combination h1
        rw [h2]; simp only [map_neg, map_mul]; ring
      refine ⟨B k, ∑ S : Finset (Fin 4), C (Q.coeff (∑ m ∈ S, Finsupp.single m 1)) *
          (if k ∈ S then C (-β * α⁻¹) else 1) *
          (∏ m ∈ S.erase k, A m) * (∏ m ∈ Sᶜ.erase k, B m), (hvars k).2, ?_, ?_⟩
      · intro v hv hmem
        obtain ⟨S, -, hS⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hmem)
        rcases Finset.mem_union.mp (vars_mul _ _ hS) with h1 | h2
        · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
          · rcases Finset.mem_union.mp (vars_mul _ _ h1a) with h1a1 | h1a2
            · simp at h1a1
            · split_ifs at h1a2 <;> simp only [vars_C, vars_one, Finset.notMem_empty] at h1a2
          · obtain ⟨m, hm, hmv⟩ := Finset.mem_biUnion.mp (hvars_prod _ _ h1b)
            exact Finset.disjoint_left.mp (antiSlots_pairwise_disjoint m k (Finset.ne_of_mem_erase hm))
              ((hvars m).1 hmv) hv
        · obtain ⟨m, hm, hmv⟩ := Finset.mem_biUnion.mp (hvars_prod _ _ h2)
          exact Finset.disjoint_left.mp (antiSlots_pairwise_disjoint m k (Finset.ne_of_mem_erase hm))
            ((hvars m).2 hmv) hv
      · rw [hP, eval4Hom, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hkS : k ∈ S
        · have hkc : k ∉ Sᶜ := fun h ↦ Finset.mem_compl.mp h hkS
          rw [← Finset.mul_prod_erase S A hkS, Finset.erase_eq_of_notMem hkc, hAk, if_pos hkS]; ring
        · have hkc : k ∈ Sᶜ := Finset.mem_compl.mpr hkS
          rw [← Finset.mul_prod_erase Sᶜ B hkc, Finset.erase_eq_of_notMem hkS, if_neg hkS]; ring
    · have hBk : B k = C (-α * β⁻¹) * A k := by
        have h1 := congrArg (C β⁻¹ * ·) hrel
        simp only [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hβ, map_one, one_mul, mul_zero] at h1
        have h2 : B k = -(C (β⁻¹ * α) * A k) := by linear_combination h1
        rw [h2]; simp only [map_neg, map_mul]; ring
      refine ⟨A k, ∑ S : Finset (Fin 4), C (Q.coeff (∑ m ∈ S, Finsupp.single m 1)) *
          (if k ∈ S then 1 else C (-α * β⁻¹)) *
          (∏ m ∈ S.erase k, A m) * (∏ m ∈ Sᶜ.erase k, B m), (hvars k).1, ?_, ?_⟩
      · intro v hv hmem
        obtain ⟨S, -, hS⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hmem)
        rcases Finset.mem_union.mp (vars_mul _ _ hS) with h1 | h2
        · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
          · rcases Finset.mem_union.mp (vars_mul _ _ h1a) with h1a1 | h1a2
            · simp at h1a1
            · split_ifs at h1a2 <;> simp only [vars_C, vars_one, Finset.notMem_empty] at h1a2
          · obtain ⟨m, hm, hmv⟩ := Finset.mem_biUnion.mp (hvars_prod _ _ h1b)
            exact Finset.disjoint_left.mp (antiSlots_pairwise_disjoint m k (Finset.ne_of_mem_erase hm))
              ((hvars m).1 hmv) hv
        · obtain ⟨m, hm, hmv⟩ := Finset.mem_biUnion.mp (hvars_prod _ _ h2)
          exact Finset.disjoint_left.mp (antiSlots_pairwise_disjoint m k (Finset.ne_of_mem_erase hm))
            ((hvars m).2 hmv) hv
      · rw [hP, eval4Hom, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hkS : k ∈ S
        · have hkc : k ∉ Sᶜ := fun h ↦ Finset.mem_compl.mp h hkS
          rw [← Finset.mul_prod_erase S A hkS, Finset.erase_eq_of_notMem hkc, if_pos hkS]; ring
        · have hkc : k ∈ Sᶜ := Finset.mem_compl.mpr hkS
          rw [← Finset.mul_prod_erase Sᶜ B hkc, Finset.erase_eq_of_notMem hkS, hBk, if_neg hkS]; ring
  obtain ⟨H, R, hHv, hRv, hHR⟩ := hfac
  rcases hirr.isUnit_or_isUnit hHR with hHu | hRu
  · have hH0 : H.vars = ∅ := vars_eq_empty_of_isUnit hHu
    have hi_in : i ∈ P.vars := by rw [hvarsP]; exact mem_univ i
    rw [hHR] at hi_in
    rcases Finset.mem_union.mp (vars_mul _ _ hi_in) with h1 | h2
    · rw [hH0] at h1; exact Finset.notMem_empty i h1
    · exact hRv i (by rw [antiSlots_eq_pair]; simp [i]) h2
  · have hR0 : R.vars = ∅ := vars_eq_empty_of_isUnit hRu
    obtain ⟨w, hw⟩ : ∃ w : Fin 8, w ∉ antiSlots k := by
      fin_cases k <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    have hw_in : w ∈ P.vars := by rw [hvarsP]; exact mem_univ w
    rw [hHR] at hw_in
    rcases Finset.mem_union.mp (vars_mul _ _ hw_in) with h1 | h2
    · exact hw (hHv h1)
    · rw [hR0] at h2; exact Finset.notMem_empty w h2

/-! ## §2. Upper-cube ratio descent (`upper_ratio_depends_only_on_x7`) & pole clearing -/

/-- Convert `f : MvPolynomial (Fin 11) K` with `f.vars ⊆ {0}` to a `Polynomial K`. -/
private def proj11Zero (f : MvPolynomial (Fin 11) K) : Polynomial K :=
  MvPolynomial.aeval (fun i : Fin 11 ↦ if i = 0 then Polynomial.X else 0) f

private theorem eval_proj11Zero (f : MvPolynomial (Fin 11) K) (x : K) :
    (proj11Zero f).eval x = MvPolynomial.eval (fun i : Fin 11 ↦ if i = 0 then x else 0) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [proj11Zero]
  | add p q hp hq => simp only [proj11Zero, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i ih =>
    simp only [proj11Zero, map_mul, aeval_X, Polynomial.eval_mul, eval_X] at ih ⊢
    rw [ih]; split_ifs <;> simp

private theorem aeval_evalX_zero_eq_toRat [Infinite K] {f : MvPolynomial (Fin 11) K}
    (hf : f.vars ⊆ {0}) (R : MvPolynomial (Fin 8) K) :
    MvPolynomial.aeval (cubeRestrict R 0) (evalX 0 (proj11Zero f)) = toRat f := by
  rw [aeval_evalX]
  have hc0 : cubeRestrict R 0 0 = toRat (X 0 : MvPolynomial (Fin 11) K) := rfl
  rw [hc0]
  have h1 : Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) (proj11Zero f) =
      toRat (Polynomial.aeval (X 0 : MvPolynomial (Fin 11) K) (proj11Zero f)) := by
    induction proj11Zero f using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, toRat_mul, map_pow]
      rfl
  rw [h1]
  congr 1
  refine MvPolynomial.funext fun z ↦ ?_
  have h2 : MvPolynomial.eval z (Polynomial.aeval (X 0 : MvPolynomial (Fin 11) K) (proj11Zero f)) =
      (proj11Zero f).eval (z 0) := by
    induction proj11Zero f using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a => simp [Polynomial.aeval_monomial]
  rw [h2, eval_proj11Zero]
  exact eval_congr_vars fun i hi ↦ by
    have : i = 0 := Finset.mem_singleton.mp (hf hi)
    simp [this]

/-- Concrete 16-vertex evaluation of `solCoord R` at a point `z : Fin 11 → K`. -/
private def evalSolCoord (R : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (i : Fin 16) : K :=
  if h : i.val < 11 then z ⟨i.val, h⟩
  else if i = 11 then solve (evalP R) ((initialOfCoords z).lowerFace 0)
  else if i = 12 then solve (evalP R) ((initialOfCoords z).lowerFace 1)
  else if i = 13 then solve (evalP R) ((initialOfCoords z).lowerFace 2)
  else if i = 14 then solve (evalP R) ((initialOfCoords z).lowerFace 3)
  else solve (evalP R) (upFace R 0 z)

/-- Every coordinate `solCoord R i` (`i : Fin 16`) is a ratio `toRat p / toRat q` whose
denominator `q` never vanishes on `{z | eval z (regPoly (evalP R)) ≠ 0}` and whose specialization
at `z` equals `evalSolCoord R z i`. -/
private theorem solCoord_rep [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hreg : regPoly (evalP R) ≠ 0) (i : Fin 16) :
    ∃ p q : MvPolynomial (Fin 11) K, q ≠ 0 ∧
      solCoord R i = toRat p / toRat q ∧
      ∀ z : Fin 11 → K, eval z (regPoly (evalP R)) ≠ 0 →
        eval z q ≠ 0 ∧ eval z p / eval z q = evalSolCoord R z i := by
  have hQ := multiAffine_evalP hR
  have hlow : ∀ ℓ : Fin 4, ∃ p q : MvPolynomial (Fin 11) K, q ≠ 0 ∧
      -toRat (lowerB (evalP R) ℓ) / toRat (lowerA (evalP R) ℓ) = toRat p / toRat q ∧
      ∀ z : Fin 11 → K, eval z (regPoly (evalP R)) ≠ 0 →
        eval z q ≠ 0 ∧ eval z p / eval z q = solve (evalP R) ((initialOfCoords z).lowerFace ℓ) := by
    intro ℓ
    refine ⟨-lowerB (evalP R) ℓ, lowerA (evalP R) ℓ, lowerA_ne_zero_of_reg hreg ℓ,
      by simp [toRat], fun z hz ↦ ?_⟩
    have hr := ((eightSlopeRegular_iff _).mp ((eval_regPoly_ne_zero_iff hQ z).mp hz)).1 ℓ
    refine ⟨by rwa [eval_lowerA hQ], ?_⟩
    rw [map_neg, eval_lowerB hQ, eval_lowerA hQ]; rfl
  have htop : ∃ p q : MvPolynomial (Fin 11) K, q ≠ 0 ∧
      -toRat (upperB (evalP R) 0) / toRat (upperA (evalP R) 0) = toRat p / toRat q ∧
      ∀ z : Fin 11 → K, eval z (regPoly (evalP R)) ≠ 0 →
        eval z q ≠ 0 ∧ eval z p / eval z q = solve (evalP R) (upFace R 0 z) := by
    refine ⟨-upperB (evalP R) 0, upperA (evalP R) 0, upperA_ne_zero_of_reg hreg 0,
      by simp [toRat], fun z hz ↦ ?_⟩
    have hr := (eightSlopeRegular_iff _).mp ((eval_regPoly_ne_zero_iff hQ z).mp hz)
    have hA : eval z (upperA (evalP R) 0) ≠ 0 := by
      rw [eval_upperA hQ _ 0 fun k ↦ hr.1 _]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr.1 _) (hr.2 0)
    refine ⟨hA, ?_⟩
    rw [map_neg, ← solve_upperFace_eq hQ _ 0 fun k ↦ hr.1 _, upFace_eq]; rfl
  fin_cases i
  · exact ⟨X 0, 1, one_ne_zero, by simp [solCoord], fun z _ ↦ by simp [evalSolCoord]⟩
  · exact ⟨X 1, 1, one_ne_zero, by simp [solCoord], fun z _ ↦ by simp [evalSolCoord]⟩
  · exact ⟨X 2, 1, one_ne_zero, by simp [solCoord], fun z _ ↦ by simp [evalSolCoord]⟩
  · exact ⟨X 3, 1, one_ne_zero, by simp [solCoord], fun z _ ↦ by simp [evalSolCoord]⟩
  · exact ⟨X 4, 1, one_ne_zero, by simp [solCoord], fun z _ ↦ by simp [evalSolCoord]⟩
  · exact ⟨X 5, 1, one_ne_zero, by simp [solCoord], fun z _ ↦ by simp [evalSolCoord]⟩
  · exact ⟨X 6, 1, one_ne_zero, by simp [solCoord], fun z _ ↦ by simp [evalSolCoord]⟩
  · exact ⟨X 7, 1, one_ne_zero, by simp [solCoord], fun z _ ↦ by simp [evalSolCoord]⟩
  · exact ⟨X 8, 1, one_ne_zero, by simp [solCoord], fun z _ ↦ by simp [evalSolCoord]⟩
  · exact ⟨X 9, 1, one_ne_zero, by simp [solCoord], fun z _ ↦ by simp [evalSolCoord]⟩
  · exact ⟨X 10, 1, one_ne_zero, by simp [solCoord], fun z _ ↦ by simp [evalSolCoord]⟩
  · exact hlow 0
  · exact hlow 1
  · exact hlow 2
  · exact hlow 3
  · exact htop

/-- Every polynomial `F : MvPolynomial (Fin 8) K` evaluated along `cubeRestrict R c` has a
rational representation `toRat N / toRat D` regular on `{z | eval z (regPoly (evalP R)) ≠ 0}`
and specializing to `eval (fun s ↦ evalSolCoord R z (cubeVertex c s)) F`. -/
private theorem aeval_cubeRestrict_rep [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hreg : regPoly (evalP R) ≠ 0) (c : Fin 8) (F : MvPolynomial (Fin 8) K) :
    ∃ N D : MvPolynomial (Fin 11) K, D ≠ 0 ∧
      aeval (cubeRestrict R c) F = toRat N / toRat D ∧
      ∀ z : Fin 11 → K, eval z (regPoly (evalP R)) ≠ 0 →
        eval z D ≠ 0 ∧ eval z N / eval z D = eval (fun s ↦ evalSolCoord R z (cubeVertex c s)) F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a, 1, one_ne_zero, ?_, fun z _ ↦ by simp⟩
    simp only [aeval_C, toRat_one, div_one]; rfl
  | add f g hf hg =>
    obtain ⟨Nf, Df, hDf, hfeq, hfev⟩ := hf
    obtain ⟨Ng, Dg, hDg, hgeq, hgev⟩ := hg
    refine ⟨Nf * Dg + Ng * Df, Df * Dg, mul_ne_zero hDf hDg, ?_, fun z hz ↦ ?_⟩
    · rw [map_add, hfeq, hgeq, toRat_add, toRat_mul, toRat_mul, toRat_mul,
        div_add_div _ _ (toRat_ne_zero_iff.mpr hDf) (toRat_ne_zero_iff.mpr hDg)]
      ring
    · obtain ⟨hDfz, hfz⟩ := hfev z hz
      obtain ⟨hDgz, hgz⟩ := hgev z hz
      refine ⟨by rw [map_mul]; exact mul_ne_zero hDfz hDgz, ?_⟩
      rw [map_add, map_add, map_mul, map_mul, map_mul, ← hfz, ← hgz, div_add_div _ _ hDfz hDgz]
      ring
  | mul_X f s hf =>
    obtain ⟨Nf, Df, hDf, hfeq, hfev⟩ := hf
    obtain ⟨Ns, Ds, hDs, hseq, hsev⟩ := solCoord_rep hR hreg (cubeVertex c s)
    refine ⟨Nf * Ns, Df * Ds, mul_ne_zero hDf hDs, ?_, fun z hz ↦ ?_⟩
    · rw [map_mul, aeval_X, hfeq, show cubeRestrict R c s = solCoord R (cubeVertex c s) from rfl,
        hseq, toRat_mul, toRat_mul, div_mul_div_comm]
    · obtain ⟨hDfz, hfz⟩ := hfev z hz
      obtain ⟨hDsz, hsz⟩ := hsev z hz
      refine ⟨by rw [map_mul]; exact mul_ne_zero hDfz hDsz, ?_⟩
      rw [map_mul, map_mul, map_mul, eval_X, ← hfz, ← hsz, div_mul_div_comm]

/-- Helper: if `G / H` takes the same value across all four upper cubes `C4..C7` of `P`, then
`revPoly G / revPoly H` takes the same value across all four lower cubes `C0..C3` of `revPoly P`. -/
private theorem eval_rat_eq_of_cubeRestrict [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {G H : MvPolynomial (Fin 8) K} (hH : ¬ P ∣ H)
    (hagree : ∀ i : Fin 4,
      aeval (cubeRestrict P 4) G / aeval (cubeRestrict P 4) H =
        aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) G /
          aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) H) :
    ∀ ℓ : Fin 4,
      aeval (cubeRestrict (revPoly P) 0) (revPoly G) /
        aeval (cubeRestrict (revPoly P) 0) (revPoly H) =
      aeval (cubeRestrict (revPoly P) ⟨ℓ.val, by omega⟩) (revPoly G) /
        aeval (cubeRestrict (revPoly P) ⟨ℓ.val, by omega⟩) (revPoly H) := by
  have hQ := multiAffine_evalP hMA
  have hQ' := multiAffine_evalP (polyMA_revPoly hMA)
  obtain ⟨hreg, hc1, hc2, hc3⟩ := (genericAgree_iff hQ).mp hGA
  have hirr_r : Irreducible (revPoly P) := irreducible_revPoly hirr
  have hMA_r : PolyMA (revPoly P) := polyMA_revPoly hMA
  have hvars_r : (revPoly P).vars = Finset.univ := vars_revPoly_eq_univ hvars
  have hGA_r : GenericAgree (evalP (revPoly P)) :=
    (genericAgree_revPoly_iff hirr hMA hvars).mpr hGA
  obtain ⟨hreg_r, -, -, -⟩ := (genericAgree_iff hQ').mp hGA_r
  have hH_ne : ∀ c : Fin 8, aeval (cubeRestrict P c) H ≠ 0 := fun c h0 ↦
    hH (dvd_of_aeval_cubeRestrict_zero_any hirr hMA hvars hGA c h0)
  have hHr_ne : ∀ c : Fin 8, aeval (cubeRestrict (revPoly P) c) (revPoly H) ≠ 0 := fun c h0 ↦ by
    obtain ⟨U, hU⟩ := dvd_of_aeval_cubeRestrict_zero_any hirr_r hMA_r hvars_r hGA_r c h0
    have h1 := congrArg revPoly hU
    rw [revPoly_revPoly, revPoly, map_mul, show rename Fin.rev (revPoly P) = P from revPoly_revPoly P] at h1
    exact hH ⟨rename Fin.rev U, h1⟩
  have hv : ∀ v : Fin 8, v ∈ P.vars := fun v ↦ by rw [hvars]; exact mem_univ v
  have hdeg7 : P.degreeOf 7 = 1 := by
    have := hMA 7; have := mem_vars_iff_degreeOf_ne_zero.mp (hv 7); omega
  have hD0 := splitDet_ne_zero hirr hMA hdeg7 (by decide : (0 : Fin 8) ≠ 7) (hv 0)
  choose Hu hHu hHu' using fun i ↦ exists_generic_splitDet_upFace hirr hMA (hv 0) (hv 4) (hv 5) (hv 6) (hv 7) i
  set Hopen : MvPolynomial (Fin 11) K :=
    regPoly (evalP P) * (∏ ℓ : Fin 4, rename (lowerCoord ℓ) (splitDet P 0)) * ∏ i : Fin 4, Hu i
  have hHopen : Hopen ≠ 0 := mul_ne_zero (mul_ne_zero hreg (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦
    rename_ne_zero_of_injective (lowerCoord_injective ℓ) hD0))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hHu i)
  have hHreg : ∀ z, eval z Hopen ≠ 0 → eval z (regPoly (evalP P)) ≠ 0 := fun z hz ↦ by
    simp only [Hopen, map_mul] at hz; exact left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hgood : ∀ z, eval z Hopen ≠ 0 →
      (initialOfCoords (revPt P z)).EightSlopeRegular (evalP (revPoly P)) ∧
      (∀ ℓ, solve (evalP (revPoly P)) ((initialOfCoords (revPt P z)).lowerFace ℓ) = z (backIdx ℓ)) ∧
      ∀ i, solve (evalP (revPoly P)) ((initialOfCoords (revPt P z)).upperFace (evalP (revPoly P)) i) = z 0 := by
    intro z hz
    have hzr := hHreg z hz
    simp only [Hopen, map_mul, map_prod] at hz
    have hzu := right_ne_zero_of_mul hz
    have hzl := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
    have hagree_z : (initialOfCoords z).Agree (evalP P) := by
      rw [agree_iff_cross_eval hQ hzr, hc1, hc2, hc3, map_zero]; exact ⟨rfl, rfl, rfl⟩
    refine rev_regular hMA ((eval_regPoly_ne_zero_iff hQ z).mp hzr) hagree_z (fun ℓ ↦ ?_)
      fun i ↦ (hHu' i z (Finset.prod_ne_zero_iff.mp hzu i (Finset.mem_univ _))).2
    have := Finset.prod_ne_zero_iff.mp hzl ℓ (Finset.mem_univ _)
    rwa [eval_rename_lowerCoord seven_not_mem_vars_splitDet] at this
  have hΦ : ∀ j, IsRatOn {z | eval z Hopen ≠ 0} fun z ↦ revPt P z j := by
    intro j
    have hlow := fun ℓ ↦ (isRatOn_solve_lower hMA ℓ).mono (U := {z | eval z Hopen ≠ 0}) hHreg
    have hup := (isRatOn_solve_upper hMA 0).mono (U := {z | eval z Hopen ≠ 0}) hHreg
    fin_cases j <;> first | exact hup | exact hlow _ | exact isRatOn_apply _ _
  have hinv : ∀ i : Fin 11, ∃ G' E' : MvPolynomial (Fin 11) K, ∀ z, eval z Hopen ≠ 0 →
      eval (revPt P z) E' ≠ 0 ∧ eval (revPt P z) G' = z i * eval (revPt P z) E' := by
    have hlowinv : ∀ ℓ : Fin 4, ∃ G' E' : MvPolynomial (Fin 11) K, ∀ z, eval z Hopen ≠ 0 →
        eval (revPt P z) E' ≠ 0 ∧ eval (revPt P z) G' = z (backIdx ℓ) * eval (revPt P z) E' := fun ℓ ↦
      ⟨-lowerB (evalP (revPoly P)) ℓ, lowerA (evalP (revPoly P)) ℓ, fun z hz ↦ by
        obtain ⟨hr, hl, -⟩ := hgood z hz
        have hsl := ((eightSlopeRegular_iff _).mp hr).1 ℓ
        rw [eval_lowerA hQ', map_neg, eval_lowerB hQ', ← hl ℓ, solve, div_mul_cancel₀ _ hsl]
        exact ⟨hsl, rfl⟩⟩
    have htopinv : ∃ G' E' : MvPolynomial (Fin 11) K, ∀ z, eval z Hopen ≠ 0 →
        eval (revPt P z) E' ≠ 0 ∧ eval (revPt P z) G' = z 0 * eval (revPt P z) E' :=
      ⟨-upperB (evalP (revPoly P)) 0, upperA (evalP (revPoly P)) 0, fun z hz ↦ by
        obtain ⟨hr, -, hu⟩ := hgood z hz
        have hr' := (eightSlopeRegular_iff _).mp hr
        have hA : eval (revPt P z) (upperA (evalP (revPoly P)) 0) ≠ 0 := by
          rw [eval_upperA hQ' _ 0 fun k ↦ hr'.1 _]
          exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr'.1 _) (hr'.2 0)
        refine ⟨hA, ?_⟩
        rw [← hu 0, solve_upperFace_eq hQ' _ 0 fun k ↦ hr'.1 _, map_neg, div_mul_cancel₀ _ hA]⟩
    have hcoord : ∀ i k : Fin 11, (∀ z, revPt P z k = z i) →
        ∃ G' E' : MvPolynomial (Fin 11) K, ∀ z, eval z Hopen ≠ 0 →
          eval (revPt P z) E' ≠ 0 ∧ eval (revPt P z) G' = z i * eval (revPt P z) E' :=
      fun i k h ↦ ⟨X k, 1, fun z _ ↦ by simp [h z]⟩
    intro i; fin_cases i
    · exact htopinv
    · exact hlowinv 3
    · exact hlowinv 2
    · exact hlowinv 1
    · exact hlowinv 0
    · exact hcoord _ 10 fun _ ↦ rfl
    · exact hcoord _ 9 fun _ ↦ rfl
    · exact hcoord _ 8 fun _ ↦ rfl
    · exact hcoord _ 7 fun _ ↦ rfl
    · exact hcoord _ 6 fun _ ↦ rfl
    · exact hcoord _ 5 fun _ ↦ rfl
  -- Pointwise vertex match: lower face `ℓ` of `revPoly P` at `revPt P z` = `Fin.rev` of upper face `ℓ.rev` of `P` at `z`!
  have hface_match : ∀ (z : Fin 11 → K), eval z Hopen ≠ 0 → ∀ (ℓ : Fin 4) (s : Fin 8),
      evalSolCoord (revPoly P) (revPt P z) (cubeVertex ⟨ℓ.val, by omega⟩ s) =
      evalSolCoord P z (cubeVertex ⟨4 + ℓ.rev.val, by omega⟩ s.rev) := by
    intro z hz ℓ s
    obtain ⟨-, hl, -⟩ := hgood z hz
    by_cases hs7 : s = 7
    · subst hs7
      fin_cases ℓ
      · exact hl 0
      · exact hl 1
      · exact hl 2
      · exact hl 3
    · fin_cases ℓ <;> fin_cases s <;>
        first | exact absurd rfl hs7 | simp [evalSolCoord, cubeVertex, revPt, Fin.rev]
  intro ℓ
  -- Get polynomial ratios on `revPoly P` for lower cubes `0` and `ℓ`!
  obtain ⟨Ng0, Dg0, hDg0, hNg0_eq, hNg0_ev⟩ := aeval_cubeRestrict_rep hMA_r hreg_r 0 (revPoly G)
  obtain ⟨Nh0, Dh0, hDh0, hNh0_eq, hNh0_ev⟩ := aeval_cubeRestrict_rep hMA_r hreg_r 0 (revPoly H)
  obtain ⟨Ngℓ, Dgℓ, hDgℓ, hNgℓ_eq, hNgℓ_ev⟩ := aeval_cubeRestrict_rep hMA_r hreg_r ⟨ℓ.val, by omega⟩ (revPoly G)
  obtain ⟨Nhℓ, Dhℓ, hDhℓ, hNhℓ_eq, hNhℓ_ev⟩ := aeval_cubeRestrict_rep hMA_r hreg_r ⟨ℓ.val, by omega⟩ (revPoly H)
  -- And on `P` for upper cubes `4 + 0.rev (= 7)` and `4 + ℓ.rev`!
  obtain ⟨Pg0, Qg0, hQg0, hPg0_eq, hPg0_ev⟩ := aeval_cubeRestrict_rep hMA hreg ⟨4 + (0 : Fin 4).rev.val, by omega⟩ G
  obtain ⟨Ph0, Qh0, hQh0, hPh0_eq, hPh0_ev⟩ := aeval_cubeRestrict_rep hMA hreg ⟨4 + (0 : Fin 4).rev.val, by omega⟩ H
  obtain ⟨Pgℓ, Qgℓ, hQgℓ, hPgℓ_eq, hPgℓ_ev⟩ := aeval_cubeRestrict_rep hMA hreg ⟨4 + ℓ.rev.val, by omega⟩ G
  obtain ⟨Phℓ, Qhℓ, hQhℓ, hPhℓ_eq, hPhℓ_ev⟩ := aeval_cubeRestrict_rep hMA hreg ⟨4 + ℓ.rev.val, by omega⟩ H
  -- From `hagree`, the cross-difference on `P` is identically 0 in `MvPolynomial (Fin 11) K`!
  have hcrossP : Pg0 * Qh0 * Phℓ * Qgℓ - Pgℓ * Qhℓ * Ph0 * Qg0 = 0 := by
    have h1 := (hagree (0 : Fin 4).rev).symm.trans (hagree ℓ.rev)
    rw [div_eq_div_iff (hH_ne _) (hH_ne _), hPg0_eq, hPh0_eq, hPgℓ_eq, hPhℓ_eq,
      div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (toRat_ne_zero_iff.mpr hQg0) (toRat_ne_zero_iff.mpr hQhℓ))
        (mul_ne_zero (toRat_ne_zero_iff.mpr hQgℓ) (toRat_ne_zero_iff.mpr hQh0))] at h1
    apply toRat_injective
    simp only [toRat_sub, toRat_mul, toRat_zero]
    linear_combination h1
  -- Therefore the cross-difference polynomial on `revPoly P` vanishes on the image of `revPt P`!
  set Δr : MvPolynomial (Fin 11) K := Ng0 * Dh0 * Nhℓ * Dgℓ - Ngℓ * Dhℓ * Nh0 * Dg0
  have hΔr_zero : Δr = 0 := by
    refine eq_zero_of_generic_left_inverse hHopen hΦ hinv fun z hz ↦ ?_
    have hzr := hHreg z hz
    have hzr' : eval (revPt P z) (regPoly (evalP (revPoly P))) ≠ 0 :=
      (eval_regPoly_ne_zero_iff hQ' _).mpr (hgood z hz).1
    obtain ⟨hDg0z, hNg0z⟩ := hNg0_ev (revPt P z) hzr'
    obtain ⟨hDh0z, hNh0z⟩ := hNh0_ev (revPt P z) hzr'
    obtain ⟨hDgℓz, hNgℓz⟩ := hNgℓ_ev (revPt P z) hzr'
    obtain ⟨hDhℓz, hNhℓz⟩ := hNhℓ_ev (revPt P z) hzr'
    obtain ⟨hQg0z, hPg0z⟩ := hPg0_ev z hzr
    obtain ⟨hQh0z, hPh0z⟩ := hPh0_ev z hzr
    obtain ⟨hQgℓz, hPgℓz⟩ := hPgℓ_ev z hzr
    obtain ⟨hQhℓz, hPhℓz⟩ := hPhℓ_ev z hzr
    have hrev_ev : ∀ (j : Fin 4) (F : MvPolynomial (Fin 8) K),
        eval (fun s ↦ evalSolCoord (revPoly P) (revPt P z) (cubeVertex ⟨j.val, by omega⟩ s)) (revPoly F) =
        eval (fun s ↦ evalSolCoord P z (cubeVertex ⟨4 + j.rev.val, by omega⟩ s)) F := fun j F ↦ by
      simp only [revPoly, eval_rename]
      exact congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun s ↦ by
        simpa [Fin.rev_rev, revPoly] using hface_match z hz j s.rev)
    have hG0 : eval (revPt P z) Ng0 / eval (revPt P z) Dg0 = eval z Pg0 / eval z Qg0 := by
      rw [hNg0z, hPg0z]; exact hrev_ev 0 G
    have hH0 : eval (revPt P z) Nh0 / eval (revPt P z) Dh0 = eval z Ph0 / eval z Qh0 := by
      rw [hNh0z, hPh0z]; exact hrev_ev 0 H
    have hGℓ : eval (revPt P z) Ngℓ / eval (revPt P z) Dgℓ = eval z Pgℓ / eval z Qgℓ := by
      rw [hNgℓz, hPgℓz]; exact hrev_ev ℓ G
    have hHℓ : eval (revPt P z) Nhℓ / eval (revPt P z) Dhℓ = eval z Phℓ / eval z Qhℓ := by
      rw [hNhℓz, hPhℓz]; exact hrev_ev ℓ H
    have hcrossP_z := congrArg (MvPolynomial.eval z) hcrossP
    simp only [map_sub, map_mul, map_zero] at hcrossP_z
    have hrat_eq : (eval (revPt P z) Ng0 / eval (revPt P z) Dg0) *
        (eval (revPt P z) Nhℓ / eval (revPt P z) Dhℓ) =
        (eval (revPt P z) Ngℓ / eval (revPt P z) Dgℓ) *
        (eval (revPt P z) Nh0 / eval (revPt P z) Dh0) := by
      rw [hG0, hH0, hGℓ, hHℓ, div_mul_div_comm, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hQg0z hQhℓz) (mul_ne_zero hQgℓz hQh0z)]
      linear_combination hcrossP_z
    rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hDg0z hDhℓz) (mul_ne_zero hDgℓz hDh0z)] at hrat_eq
    simp only [Δr, map_sub, map_mul]; linear_combination hrat_eq
  rw [div_eq_div_iff (hHr_ne 0) (hHr_ne ⟨ℓ.val, by omega⟩),
    hNg0_eq, hNh0_eq, hNgℓ_eq, hNhℓ_eq, div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (toRat_ne_zero_iff.mpr hDg0) (toRat_ne_zero_iff.mpr hDhℓ))
      (mul_ne_zero (toRat_ne_zero_iff.mpr hDgℓ) (toRat_ne_zero_iff.mpr hDh0))]
  have h0 := congrArg toRat hΔr_zero
  simp only [Δr, toRat_sub, toRat_mul, toRat_zero] at h0
  linear_combination h0

/-- **Upper-cube ratio descent (`upper_ratio_depends_only_on_x7`)**: if `G / H` takes the same
value on all four upper cubes `C4..C7` of `P`, then there exist `N D : Polynomial K` with `D ≠ 0`
such that `P ∣ (evalX 7 D * G - evalX 7 N * H)`. -/
theorem upper_ratio_depends_only_on_x7 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {G H : MvPolynomial (Fin 8) K} (hH : ¬ P ∣ H)
    (hagree : ∀ i : Fin 4,
      aeval (cubeRestrict P 4) G / aeval (cubeRestrict P 4) H =
        aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) G /
          aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) H) :
    ∃ N D : Polynomial K, D ≠ 0 ∧ P ∣ (evalX 7 D * G - evalX 7 N * H) := by
  have hrev_eq := eval_rat_eq_of_cubeRestrict hirr hMA hvars hGA hH hagree
  have hirr_r : Irreducible (revPoly P) := irreducible_revPoly hirr
  have hMA_r : PolyMA (revPoly P) := polyMA_revPoly hMA
  have hvars_r : (revPoly P).vars = Finset.univ := vars_revPoly_eq_univ hvars
  have hGA_r : GenericAgree (evalP (revPoly P)) :=
    (genericAgree_revPoly_iff hirr hMA hvars).mpr hGA
  obtain ⟨hreg_r, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA_r)).mp hGA_r
  let Fr (ℓ : Fin 4) : RatF (Fin 11) K :=
    aeval (cubeRestrict (revPoly P) ⟨ℓ.val, by omega⟩) (revPoly G) /
      aeval (cubeRestrict (revPoly P) ⟨ℓ.val, by omega⟩) (revPoly H)
  -- `pderivFrac u (Fr 0) = 0` for EVERY `u ≠ 0` because for each `u ≠ 0`, some lower cube `ℓ` misses `u`!
  have hmiss : ∀ u : Fin 11, u ≠ 0 → ∃ ℓ : Fin 4, ∀ s : Fin 8, s ≠ 7 → faceMap ℓ s ≠ u := by
    intro u hu
    fin_cases u
    · exact absurd rfl hu
    · exact ⟨3, fun s hs ↦ by fin_cases s <;> first | exact absurd rfl hs | decide⟩
    · exact ⟨2, fun s hs ↦ by fin_cases s <;> first | exact absurd rfl hs | decide⟩
    · exact ⟨1, fun s hs ↦ by fin_cases s <;> first | exact absurd rfl hs | decide⟩
    · exact ⟨0, fun s hs ↦ by fin_cases s <;> first | exact absurd rfl hs | decide⟩
    · exact ⟨3, fun s hs ↦ by fin_cases s <;> first | exact absurd rfl hs | decide⟩
    · exact ⟨3, fun s hs ↦ by fin_cases s <;> first | exact absurd rfl hs | decide⟩
    · exact ⟨3, fun s hs ↦ by fin_cases s <;> first | exact absurd rfl hs | decide⟩
    · exact ⟨2, fun s hs ↦ by fin_cases s <;> first | exact absurd rfl hs | decide⟩
    · exact ⟨2, fun s hs ↦ by fin_cases s <;> first | exact absurd rfl hs | decide⟩
    · exact ⟨1, fun s hs ↦ by fin_cases s <;> first | exact absurd rfl hs | decide⟩
  have hpd_zero : ∀ u : Fin 11, u ∉ ({0} : Finset (Fin 11)) → pderivFrac u (Fr 0) = 0 := by
    intro u hu
    have hu0 : u ≠ 0 := by simpa using hu
    obtain ⟨ℓ, hℓ⟩ := hmiss u hu0
    dsimp only [Fr]
    change pderivFrac u (aeval (cubeRestrict (revPoly P) 0) (revPoly G) /
      aeval (cubeRestrict (revPoly P) 0) (revPoly H)) = 0
    rw [hrev_eq ℓ]
    have hc_zero : ∀ s : Fin 8, pderivFrac u (cubeRestrict (revPoly P) ⟨ℓ.val, by omega⟩ s) = 0 := by
      intro s
      by_cases hs7 : s = 7
      · subst hs7
        have hc7 : cubeRestrict (revPoly P) ⟨ℓ.val, by omega⟩ 7 = solCoord (revPoly P) ⟨11 + ℓ.val, by omega⟩ := by
          fin_cases ℓ <;> rfl
        rw [hc7]
        exact pderivFrac_solCoord_lower_eq_zero hreg_r u ℓ hℓ
      · rw [cubeRestrict_lower_ne_seven (revPoly P) ℓ hs7, pderivFrac_X,
          if_neg (hℓ s hs7)]
    have haev_zero : ∀ F : MvPolynomial (Fin 8) K,
        pderivFrac u (aeval (cubeRestrict (revPoly P) ⟨ℓ.val, by omega⟩) F) = 0 := fun F ↦ by
      rw [pderivFrac_aeval]; exact Finset.sum_eq_zero fun s _ ↦ by rw [hc_zero s, mul_zero]
    rw [pderivFrac_div, haev_zero, haev_zero]; simp
  obtain ⟨N0, D0, hD0, -, hN0v, hD0v, hND0⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := ({0} : Finset (Fin 11))) hpd_zero
  let N := proj11Zero N0
  let D := proj11Zero D0
  have hD_ne : D ≠ 0 := by
    intro h0
    have h1 := aeval_evalX_zero_eq_toRat hD0v (revPoly P)
    dsimp only [D] at h0
    rw [h0, evalX_zero, map_zero] at h1
    exact hD0 (toRat_injective (by rw [← h1, toRat_zero]))
  have hHr0 : aeval (cubeRestrict (revPoly P) 0) (revPoly H) ≠ 0 := fun h0 ↦ by
    obtain ⟨U, hU⟩ := dvd_of_aeval_cubeRestrict_zero_any hirr_r hMA_r hvars_r hGA_r 0 h0
    have h1 := congrArg revPoly hU
    rw [revPoly_revPoly, revPoly, map_mul, show rename Fin.rev (revPoly P) = P from revPoly_revPoly P] at h1
    exact hH ⟨rename Fin.rev U, h1⟩
  have hvan_r : aeval (cubeRestrict (revPoly P) 0) (evalX 0 D * revPoly G - evalX 0 N * revPoly H) = 0 := by
    dsimp only [D, N]
    simp only [map_sub, map_mul, aeval_evalX_zero_eq_toRat hD0v, aeval_evalX_zero_eq_toRat hN0v]
    have hND0' : aeval (cubeRestrict (revPoly P) 0) (revPoly G) /
        aeval (cubeRestrict (revPoly P) 0) (revPoly H) = toRat N0 / toRat D0 := hND0
    have hcross := (div_eq_div_iff hHr0 (toRat_ne_zero_iff.mpr hD0)).mp hND0'
    linear_combination hcross
  obtain ⟨U, hU⟩ := dvd_of_aeval_cubeRestrict_zero_any hirr_r hMA_r hvars_r hGA_r 0 hvan_r
  refine ⟨N, D, hD_ne, revPoly U, ?_⟩
  have h1 := congrArg revPoly hU
  simp only [revPoly, map_sub, map_mul] at h1
  have hrevP : rename Fin.rev (rename Fin.rev P) = P := revPoly_revPoly P
  have hrevG : rename Fin.rev (rename Fin.rev G) = G := revPoly_revPoly G
  have hrevH : rename Fin.rev (rename Fin.rev H) = H := revPoly_revPoly H
  have hrevD : rename Fin.rev (evalX 0 D) = evalX 7 D := revPoly_evalX 0 D
  have hrevN : rename Fin.rev (evalX 0 N) = evalX 7 N := revPoly_evalX 0 N
  rw [hrevP, hrevG, hrevH, hrevD, hrevN] at h1
  exact h1

set_option maxHeartbeats 1200000 in
/-- **Pole clearing & degree bound (`poly_div_clear_of_dvd_deriv`)**: if
`P ∣ (evalX 7 D * G - evalX 7 N * pderiv 7 P)` with `D ≠ 0`, `G.degreeOf 0 ≤ 1`, and
`G.degreeOf 7 ≤ 1`, over `[IsAlgClosed K]`, then `D` divides `N` and `φ := N / D` satisfies
`φ.natDegree ≤ 2` and `P ∣ (G - evalX 7 φ * pderiv 7 P)`. -/
theorem poly_div_clear_of_dvd_deriv [IsAlgClosed K] [CharZero K] {P G : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hG0 : G.degreeOf 0 ≤ 1) (hG7 : G.degreeOf 7 ≤ 1)
    {N D : Polynomial K} (hD : D ≠ 0)
    (hdvd : P ∣ (evalX 7 D * G - evalX 7 N * pderiv 7 P)) :
    ∃ φ : Polynomial K, φ.natDegree ≤ 2 ∧ P ∣ (G - evalX 7 φ * pderiv 7 P) := by
  classical
  -- Reduce `(N, D)` to coprime `(N', D')` by dividing by `g := gcd N D`!
  let g := EuclideanDomain.gcd N D
  have hg_ne : g ≠ 0 := fun h0 ↦ hD (by
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right N D; dsimp only [g] at h0; rw [h0, zero_mul] at hq; exact hq)
  obtain ⟨N', hN'⟩ := EuclideanDomain.gcd_dvd_left N D
  obtain ⟨D', hD'⟩ := EuclideanDomain.gcd_dvd_right N D
  have hD'_ne : D' ≠ 0 := fun h0 ↦ hD (by rw [hD', h0, mul_zero])
  have hcop : IsCoprime N' D' := by
    obtain ⟨u, v, huv⟩ : ∃ u v : Polynomial K, u * N + v * D = g :=
      ⟨EuclideanDomain.gcdA N D, EuclideanDomain.gcdB N D, by
        dsimp only [g]; rw [EuclideanDomain.gcd_eq_gcd_ab N D]; ring⟩
    refine ⟨u, v, ?_⟩
    have hmul : g * (u * N' + v * D' - 1) = 0 := by
      have : g * (u * N' + v * D') = g := by
        calc g * (u * N' + v * D') = u * (g * N') + v * (g * D') := by ring
          _ = u * N + v * D := by rw [← hN', ← hD']
          _ = g := huv
      linear_combination this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hg_ne)
  have hP_ndvd_g : ¬ P ∣ evalX 7 g := fun ⟨U, hU⟩ ↦ by
    have hne : evalX 7 g ≠ 0 := mt (evalX_eq_zero_iff 7 g).mp hg_ne
    have hU0 : U ≠ 0 := fun h0 ↦ hne (by rw [hU, h0, mul_zero])
    have hd := congrArg (degreeOf 0) hU
    rw [degreeOf_mul_eq_add hirr.ne_zero hU0, degreeOf_evalX_of_ne (by decide)] at hd
    have hP0 : P.degreeOf 0 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 0)
    omega
  have hdvd' : P ∣ (evalX 7 D' * G - evalX 7 N' * pderiv 7 P) := by
    have hfac : evalX 7 D * G - evalX 7 N * pderiv 7 P =
        evalX 7 g * (evalX 7 D' * G - evalX 7 N' * pderiv 7 P) := by
      have hD_e : evalX 7 D = evalX 7 g * evalX 7 D' := by
        dsimp only [g]; rw [← evalX_mul, ← hD']
      have hN_e : evalX 7 N = evalX 7 g * evalX 7 N' := by
        dsimp only [g]; rw [← evalX_mul, ← hN']
      rw [hD_e, hN_e]; ring
    rw [hfac] at hdvd
    exact (hirr.prime.dvd_or_dvd hdvd).resolve_left hP_ndvd_g
  obtain ⟨U, hU⟩ := hdvd'
  -- Step A: `U.degreeOf 0 = 0` (`0 ∉ U.vars`)!
  have hU_deg0 : U.degreeOf 0 = 0 := by
    by_cases hU0 : U = 0
    · simp [hU0]
    · have hRHS0 : (evalX 7 D' * G - evalX 7 N' * pderiv 7 P).degreeOf 0 ≤ 1 := by
        refine (degreeOf_sub_le 0 _ _).trans (max_le ?_ ?_)
        · exact (degreeOf_mul_le 0 _ _).trans
            (by rw [degreeOf_evalX_of_ne (by decide), zero_add]; exact hG0)
        · exact (degreeOf_mul_le 0 _ _).trans
            (by rw [degreeOf_evalX_of_ne (by decide), zero_add]; exact (degreeOf_pderiv_le_self 7 0 P).trans (hMA 0))
      have hd := congrArg (degreeOf 0) hU
      rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hd
      have hP0 : P.degreeOf 0 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 0)
      omega
  -- Step B: `D'.natDegree = 0` (no roots in `IsAlgClosed K`!)
  have hD'_deg0 : D'.natDegree = 0 := by
    by_contra hpos
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root D' (by
      rw [Polynomial.degree_eq_natDegree hD'_ne]; exact_mod_cast hpos)
    rw [Polynomial.IsRoot] at hr
    have hNr_ne : N'.eval r ≠ 0 := by
      intro hNr
      obtain ⟨a, b, hab⟩ := hcop
      have h1 := congrArg (Polynomial.eval r) hab
      simp [Polynomial.eval_add, Polynomial.eval_mul, hr, hNr] at h1
    -- Specialize `X 7 ↦ C r` via `ev7 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K`!
    let ev7 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
      MvPolynomial.aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 (C r))
    have hev7_evalX : ∀ p : Polynomial K, ev7 (evalX 7 p) = C (p.eval r) := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [evalX_add, hp, hq]
      | monomial n a => simp [ev7, evalX, Polynomial.aeval_monomial, Polynomial.eval_monomial]
    have hev7_no7 : ∀ F : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ F.vars → ev7 F = F := fun F hF ↦ by
      have h1 : ev7 F = MvPolynomial.aeval (X : Fin 8 → MvPolynomial (Fin 8) K) F :=
        aeval_congr_vars fun v hv ↦ Function.update_of_ne (fun h ↦ by subst h; exact hF hv) _ _
      simpa using h1
    have hP_split : P = (X 7 - C r) * pderiv 7 P + ev7 P := by
      have h1 := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
      have h2 : ev7 P = C r * pderiv 7 P + evalVarZero 7 P := by
        conv_lhs => rw [h1]
        rw [map_add, map_mul, hev7_no7 (pderiv 7 P) (notMem_vars_pderiv_of_deg_le_one (hMA 7)),
          hev7_no7 (evalVarZero 7 P) (notMem_vars_evalVarZero 7 P)]
        simp [ev7, mul_comm]
      linear_combination h1 - h2
    have hspec := congrArg ev7 hU
    simp only [map_sub, map_mul, hev7_evalX, hr, map_zero, zero_mul, zero_sub,
      hev7_no7 (pderiv 7 P) (notMem_vars_pderiv_of_deg_le_one (hMA 7))] at hspec
    -- `ev7 P ∣ C (N'.eval r) * pderiv 7 P`, so `ev7 P ∣ pderiv 7 P`!
    have hdiv_pd : ev7 P ∣ pderiv 7 P := ⟨C (-(N'.eval r)⁻¹) * ev7 U, by
      have h1 := congrArg (C (-(N'.eval r)⁻¹) * ·) hspec.symm
      simp only [map_neg, mul_neg, neg_mul, neg_neg, ← mul_assoc, ← C_mul,
        inv_mul_cancel₀ hNr_ne, map_one, one_mul] at h1
      rw [map_neg]; linear_combination -h1⟩
    -- Since `P = (X 7 - C r) * pderiv 7 P + ev7 P`, `ev7 P ∣ P`!
    have hdiv_P : ev7 P ∣ P := by
      conv_rhs => rw [hP_split]
      exact dvd_add (dvd_mul_of_dvd_right hdiv_pd _) (dvd_refl _)
    -- `ev7 P` cannot be associate to `P` (since `7 ∉ (ev7 P).vars`), so `IsUnit (ev7 P)`!
    have hev7_unit : IsUnit (ev7 P) := by
      obtain ⟨W, hW⟩ := hdiv_P
      rcases hirr.isUnit_or_isUnit hW with hu | hWu
      · exact hu
      · exfalso
        have hW0 : W.vars = ∅ := vars_eq_empty_of_isUnit hWu
        have h7P : (7 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 7
        rw [hW] at h7P
        rcases Finset.mem_union.mp (vars_mul _ _ h7P) with h1 | h2
        · have hev7_no7' : (7 : Fin 8) ∉ (ev7 P).vars := by
            have h2 : ev7 P = C r * pderiv 7 P + evalVarZero 7 P := by
              conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)]
              rw [map_add, map_mul, hev7_no7 (pderiv 7 P) (notMem_vars_pderiv_of_deg_le_one (hMA 7)),
                hev7_no7 (evalVarZero 7 P) (notMem_vars_evalVarZero 7 P)]
              simp [ev7, mul_comm]
            rw [h2]; intro h7
            rcases Finset.mem_union.mp (vars_add_subset _ _ h7) with ha | hb
            · rcases Finset.mem_union.mp (vars_mul _ _ ha) with ha1 | ha2
              · simp at ha1
              · exact notMem_vars_pderiv_of_deg_le_one (hMA 7) ha2
            · exact notMem_vars_evalVarZero 7 P hb
          exact hev7_no7' h1
        · rw [hW0] at h2; exact Finset.notMem_empty 7 h2
    -- `IsUnit (ev7 P)` ⇒ `ev7 P = C c` (`c ≠ 0`) ⇒ `0 ∈ (pderiv 7 P).vars`,
    -- YET `-C (N'.eval r) * pderiv 7 P = C c * ev7 U` has `0 ∉ (ev7 U).vars`! CONTRADICTION!
    have hev7_C : ev7 P = C ((ev7 P).coeff 0) := eq_C_of_vars_empty (vars_eq_empty_of_isUnit hev7_unit)
    have h0_pd : (0 : Fin 8) ∈ (pderiv 7 P).vars := by
      have h0P : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
      rw [hP_split, hev7_C] at h0P
      rcases Finset.mem_union.mp (vars_add_subset _ _ h0P) with ha | hb
      · rcases Finset.mem_union.mp (vars_mul _ _ ha) with ha1 | ha2
        · rw [sub_eq_add_neg] at ha1
          rcases Finset.mem_union.mp (vars_add_subset _ _ ha1) with h7 | hc
          · simp [vars_X] at h7
          · rw [vars_neg] at hc; simp [vars_C] at hc
        · exact ha2
      · simp at hb
    -- Clean `0 ∉ (ev7 U).vars` via `F.as_sum`!
    have h0_ev7U' : (0 : Fin 8) ∉ (ev7 U).vars := by
      have hU_no0 : (0 : Fin 8) ∉ U.vars := fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp h hU_deg0
      have hdeg0_ev7 : ∀ F : MvPolynomial (Fin 8) K, F.degreeOf 0 = 0 → (ev7 F).degreeOf 0 = 0 := by
        intro F hF
        rw [F.as_sum, map_sum]
        refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le 0 _ _).trans (Finset.sup_le fun m hm ↦ ?_))
        have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero
          ((degreeOf_eq_sup 0 F ▸ Finset.le_sup (f := fun e : Fin 8 →₀ ℕ ↦ e 0) hm).trans hF.le)
        simp only [ev7, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
        refine (degreeOf_C_mul_le _ 0 _).trans ((degreeOf_prod_le 0 _ _).trans ?_)
        rw [Finset.sum_eq_zero]
        · intro v hv
          have hv0 : v ≠ 0 := fun h ↦ by subst h; exact (Finsupp.mem_support_iff.mp hv) hm0
          by_cases hv7 : v = 7
          · subst hv7; rw [Function.update_self, ← map_pow, degreeOf_C]
          · rw [Function.update_of_ne hv7]
            exact Nat.eq_zero_of_le_zero ((degreeOf_pow_le 0 _ _).trans (by rw [degreeOf_X]; simp [hv0.symm]))
      exact mt mem_vars_iff_degreeOf_ne_zero.mp (not_not.mpr (hdeg0_ev7 U hU_deg0))
    -- Now `0 ∉ (C c * ev7 U).vars`, contradicting `0 ∈ (pderiv 7 P).vars`!
    have h0_lhs : (0 : Fin 8) ∈ (-(C (N'.eval r) * pderiv 7 P)).vars := by
      rw [vars_neg, vars_C_mul_eq hNr_ne]; exact h0_pd
    rw [hspec, hev7_C] at h0_lhs
    rcases Finset.mem_union.mp (vars_mul _ _ h0_lhs) with h1 | h2
    · simp at h1
    · exact h0_ev7U' h2
  -- Step C: `D' = C d0` (`d0 ≠ 0`), set `φ := C d0⁻¹ * N'`, then `P ∣ (G - evalX 7 φ * pderiv 7 P)`!
  set d0 := D'.coeff 0
  have hD'_C : D' = Polynomial.C d0 := Polynomial.eq_C_of_natDegree_eq_zero hD'_deg0
  have hd0_ne : d0 ≠ 0 := fun h ↦ hD'_ne (by rw [hD'_C, h, map_zero])
  let φ : Polynomial K := Polynomial.C d0⁻¹ * N'
  let U' : MvPolynomial (Fin 8) K := C d0⁻¹ * U
  have hU'_eq : G - evalX 7 φ * pderiv 7 P = P * U' := by
    have h1 := congrArg (C d0⁻¹ * ·) hU
    rw [hD'_C, evalX_C] at h1
    simp only [mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd0_ne, map_one, one_mul] at h1
    dsimp only [φ, U']; rw [evalX_mul, evalX_C]; linear_combination h1
  have hU'_deg0 : U'.degreeOf 0 = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le U 0 _).trans hU_deg0.le)
  -- Step D: Prove `φ.natDegree ≤ 2`!
  have hφ_deg : φ.natDegree ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    set d := φ.natDegree
    have hd3 : 3 ≤ d := hgt
    have hφ_ne : φ ≠ 0 := fun h0 ↦ by simp [d, h0] at hd3
    have hpd7_ne : pderiv 7 P ≠ 0 := fun h0 ↦
      notMem_vars_of_pderiv_eq_zero h0 (by rw [hvars]; exact mem_univ 7)
    have hP7 : P.degreeOf 7 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 7)
    have hpd7_deg7 : (pderiv 7 P).degreeOf 7 = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hMA 7)))
    have hB7_deg7 : (evalVarZero 7 P).degreeOf 7 = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_evalVarZero 7 P))
    have hφH_deg7 : (evalX 7 φ * pderiv 7 P).degreeOf 7 = d := by
      rw [degreeOf_mul_eq_add (mt (evalX_eq_zero_iff 7 φ).mp hφ_ne) hpd7_ne,
        degreeOf_evalX_self, hpd7_deg7, add_zero]
    -- Since `G.degreeOf 7 ≤ 1 < d`, `P * U'` has `degreeOf 7 = d`, so `U' ≠ 0` and `U'.degreeOf 7 = d - 1`!
    have hU'_ne : U' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hU'_eq
      have hG_eq : G = evalX 7 φ * pderiv 7 P := sub_eq_zero.mp hU'_eq
      rw [hG_eq, hφH_deg7] at hG7; omega
    have hPU'_deg7 : (P * U').degreeOf 7 = d := by
      have h1 : evalX 7 φ * pderiv 7 P = G - P * U' := by linear_combination -hU'_eq
      have hle1 : (P * U').degreeOf 7 ≤ d := by
        rw [← hU'_eq]; exact (degreeOf_sub_le 7 _ _).trans (max_le (by omega) (by rw [hφH_deg7]))
      have hle2 : d ≤ (P * U').degreeOf 7 := by
        have := degreeOf_sub_le 7 G (P * U')
        rw [← h1, hφH_deg7] at this; omega
      omega
    have hU'_deg7 : U'.degreeOf 7 = d - 1 := by
      rw [degreeOf_mul_eq_add hirr.ne_zero hU'_ne, hP7] at hPU'_deg7; omega
    -- Extract the coefficient polynomials `C_k(F)` of `X 7 ^ k` via `MvPolynomial.finSuccEquiv` / direct `coeff`!
    -- For any `F : MvPolynomial (Fin 8) K` and `k : ℕ`, define `coeff7 k F` as the sum of monomials with `m 7 = k` (with `X 7` stripped):
    let coeff7 (k : ℕ) (F : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
      ∑ m ∈ F.support.filter (fun m : Fin 8 →₀ ℕ ↦ m 7 = k),
        monomial (m - Finsupp.single 7 k) (F.coeff m)
    have hcoeff7_eq : ∀ (k : ℕ) (F : MvPolynomial (Fin 8) K) (e : Fin 8 →₀ ℕ),
        (coeff7 k F).coeff e = if e 7 = 0 then F.coeff (e + Finsupp.single 7 k) else 0 := by
      intro k F e
      simp only [coeff7, coeff_sum, coeff_monomial]
      by_cases he7 : e 7 = 0
      · rw [if_pos he7]
        by_cases hmem : e + Finsupp.single 7 k ∈ F.support
        · rw [Finset.sum_eq_single (e + Finsupp.single 7 k)]
          · simp
          · intro m hm hne; rw [if_neg]; intro heq; apply hne
            have hm7 := (Finset.mem_filter.mp hm).2
            ext v
            have hv := congrArg (fun f : Fin 8 →₀ ℕ ↦ f v) heq
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hv ⊢
            by_cases hv7 : v = 7
            · subst hv7; simp [hm7, he7]
            · simp [Ne.symm hv7] at hv ⊢; exact hv
          · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨hmem, by simp [he7]⟩)
        · rw [notMem_support_iff.mp hmem]
          exact Finset.sum_eq_zero fun m hm ↦ by
            rw [if_neg]; intro heq; apply hmem
            have hm7 := (Finset.mem_filter.mp hm).2
            have heq' : m = e + Finsupp.single 7 k := by
              ext v
              have hv := congrArg (fun f : Fin 8 →₀ ℕ ↦ f v) heq
              simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hv ⊢
              by_cases hv7 : v = 7
              · subst hv7; simp [hm7, he7]
              · simp [Ne.symm hv7] at hv ⊢; exact hv
            exact heq' ▸ (Finset.mem_filter.mp hm).1
      · rw [if_neg he7]
        exact Finset.sum_eq_zero fun m hm ↦ by
          rw [if_neg]; intro heq
          have hm7 := (Finset.mem_filter.mp hm).2
          have hv := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 7) heq
          simp [hm7] at hv; exact he7 hv.symm
    have hcoeff7_zero_of_lt : ∀ (k : ℕ) (F : MvPolynomial (Fin 8) K), F.degreeOf 7 < k → coeff7 k F = 0 := by
      intro k F hlt; ext e; rw [hcoeff7_eq, MvPolynomial.coeff_zero]
      split_ifs with he7
      · by_contra hnz
        have hle := degreeOf_eq_sup 7 F ▸ Finset.le_sup (f := fun m : Fin 8 →₀ ℕ ↦ m 7) (mem_support_iff.mpr hnz)
        simp [he7] at hle; omega
      · rfl
    have hcoeff7_sub : ∀ (k : ℕ) (F1 F2 : MvPolynomial (Fin 8) K),
        coeff7 k (F1 - F2) = coeff7 k F1 - coeff7 k F2 := fun k F1 F2 ↦ by
      ext e; simp only [coeff_sub, hcoeff7_eq]; split_ifs <;> simp
    have hcoeff7_mul_no7 : ∀ (k : ℕ) (F H : MvPolynomial (Fin 8) K), H.degreeOf 7 = 0 →
        coeff7 k (F * H) = coeff7 k F * H := fun k F H hH0 ↦ by
      ext e; rw [hcoeff7_eq, coeff_mul, coeff_mul]
      by_cases he7 : e 7 = 0
      · rw [if_pos he7]
        have h1 : ∀ p : (Fin 8 →₀ ℕ) × (Fin 8 →₀ ℕ), p.2 ∈ H.support → p.2 7 = 0 := fun p hp ↦
          Nat.eq_zero_of_le_zero ((degreeOf_eq_sup 7 H ▸ Finset.le_sup (f := fun m : Fin 8 →₀ ℕ ↦ m 7) hp).trans hH0.le)
        -- Match `a + b = e + single 7 k` with `b 7 = 0` ↔ `a' + b = e` with `a' = a - single 7 k`!
        refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (p.1 - Finsupp.single 7 k, p.2)) ?_ ?_ ?_ ?_
        · intro ⟨a, b⟩ hab hnz
          have hb0 : b 7 = 0 := h1 (a, b) (mem_support_iff.mpr (right_ne_zero_of_mul hnz))
          have ha7 : a 7 = k := by
            have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 7) (Finset.mem_antidiagonal.mp hab)
            simp [hb0, he7] at this; exact this
          refine Finset.mem_antidiagonal.mpr ?_
          ext v; have hv := congrArg (fun f : Fin 8 →₀ ℕ ↦ f v) (Finset.mem_antidiagonal.mp hab)
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hv ⊢
          by_cases hv7 : v = 7
          · subst hv7; simp [ha7, hb0, he7]
          · simp [Ne.symm hv7] at hv ⊢; exact hv
        · intro ⟨a1, b1⟩ h1' hnz1 ⟨a2, b2⟩ h2' hnz2 heq
          have hb1 : b1 7 = 0 := h1 (a1, b1) (mem_support_iff.mpr (right_ne_zero_of_mul hnz1))
          have hb2 : b2 7 = 0 := h1 (a2, b2) (mem_support_iff.mpr (right_ne_zero_of_mul hnz2))
          have ha1 : a1 7 = k := by
            have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 7) (Finset.mem_antidiagonal.mp h1')
            simp [hb1, he7] at this; exact this
          have ha2 : a2 7 = k := by
            have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 7) (Finset.mem_antidiagonal.mp h2')
            simp [hb2, he7] at this; exact this
          simp only [Prod.mk.injEq] at heq ⊢
          refine ⟨?_, heq.2⟩
          ext v; have hv := congrArg (fun f : Fin 8 →₀ ℕ ↦ f v) heq.1
          simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hv
          by_cases hv7 : v = 7
          · subst hv7; simp [ha1, ha2]
          · simp [Ne.symm hv7] at hv; exact hv
        · intro ⟨a', b⟩ hab hnz
          have ha'7 : a' 7 = 0 := by
            have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 7) (Finset.mem_antidiagonal.mp hab)
            simp [he7] at this; exact this.1
          have hmem : (a' + Finsupp.single 7 k, b) ∈ Finset.antidiagonal (e + Finsupp.single 7 k) := by
            rw [Finset.mem_antidiagonal, ← Finset.mem_antidiagonal.mp hab, add_right_comm]
          refine ⟨(a' + Finsupp.single 7 k, b), hmem, ?_, ?_⟩
          · rw [hcoeff7_eq, if_pos ha'7] at hnz; exact hnz
          · simp
        · intro ⟨a, b⟩ hab hnz
          have hb0 : b 7 = 0 := h1 (a, b) (mem_support_iff.mpr (right_ne_zero_of_mul hnz))
          have ha7 : a 7 = k := by
            have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 7) (Finset.mem_antidiagonal.mp hab)
            simp [hb0, he7] at this; exact this
          rw [hcoeff7_eq, if_pos (by simp [ha7])]
          have ha_eq : a - Finsupp.single 7 k + Finsupp.single 7 k = a := by
            ext v; by_cases hv7 : v = 7 <;> simp [hv7, ha7]
          rw [ha_eq]
      · rw [if_neg he7]
        refine (Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_).symm
        by_cases ha7 : a 7 = 0
        · by_cases hb7 : b 7 = 0
          · exfalso; apply he7
            have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 7) (Finset.mem_antidiagonal.mp hab)
            simp [ha7, hb7] at this; exact this.symm
          · have hb_not : b ∉ H.support := fun h ↦ hb7 (Nat.eq_zero_of_le_zero
              ((degreeOf_eq_sup 7 H ▸ Finset.le_sup (f := fun m : Fin 8 →₀ ℕ ↦ m 7) h).trans hH0.le))
            rw [notMem_support_iff.mp hb_not, mul_zero]
        · rw [hcoeff7_eq, if_neg ha7, zero_mul]
    have hcoeff7_mul_P : ∀ (k : ℕ) (F : MvPolynomial (Fin 8) K),
        coeff7 (k + 1) (P * F) = coeff7 k F * pderiv 7 P + coeff7 (k + 1) F * evalVarZero 7 P := by
      intro k F
      have hP_sp : P * F = (F * X 7) * pderiv 7 P + F * evalVarZero 7 P := by
        conv_lhs => arg 1; rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)]
        ring
      have hadd : ∀ A B, coeff7 (k + 1) (A + B) = coeff7 (k + 1) A + coeff7 (k + 1) B := fun A B ↦ by
        ext e; simp only [MvPolynomial.coeff_add, hcoeff7_eq]; split_ifs <;> simp
      have hX7 : coeff7 (k + 1) (F * X 7) = coeff7 k F := by
        ext e; simp only [hcoeff7_eq]
        by_cases he7 : e 7 = 0
        · rw [if_pos he7, if_pos he7, show e + Finsupp.single 7 (k + 1) = (e + Finsupp.single 7 k) + Finsupp.single 7 1 by
            ext v; by_cases hv7 : v = 7
            · subst hv7; simp; omega
            · simp [Ne.symm hv7], coeff_mul_X]
        · rw [if_neg he7, if_neg he7]
      rw [hP_sp, hadd, hcoeff7_mul_no7 _ _ _ hpd7_deg7, hcoeff7_mul_no7 _ _ _ hB7_deg7, hX7]
    have hcoeff7_evalX : ∀ (k : ℕ) (p : Polynomial K), coeff7 k (evalX 7 p) = C (p.coeff k) := fun k p ↦ by
      ext e; rw [hcoeff7_eq, coeff_evalX, coeff_C]
      by_cases he7 : e 7 = 0
      · rw [if_pos he7]
        by_cases he0 : e = 0
        · subst he0; simp
        · rw [if_neg (Ne.symm he0), if_neg]
          intro heq; apply he0; ext v
          have hv := congrArg (fun f : Fin 8 →₀ ℕ ↦ f v) heq
          by_cases hv7 : v = 7
          · subst hv7; exact he7
          · simp [hv7] at hv; exact hv
      · rw [if_neg he7, if_neg (fun h ↦ he7 (by simp [← h]))]
    -- Apply `coeff7 d` and `coeff7 (d - 1)` to `G - evalX 7 φ * pderiv 7 P = P * U'`!
    have hd_eq : d = (d - 1) + 1 := by omega
    have htop := congrArg (coeff7 d) hU'_eq
    rw [hcoeff7_sub, hcoeff7_zero_of_lt d G (by omega), zero_sub,
      hcoeff7_mul_no7 d (evalX 7 φ) (pderiv 7 P) hpd7_deg7, hcoeff7_evalX,
      hd_eq, hcoeff7_mul_P (d - 1) U', hcoeff7_zero_of_lt ((d - 1) + 1) U' (by omega),
      zero_mul, add_zero, ← hd_eq] at htop
    -- `coeff7 (d - 1) U' = -C (φ.coeff d)`!
    have hU_top : coeff7 (d - 1) U' = C (-(φ.coeff d)) := by
      have hmul : (coeff7 (d - 1) U' + C (φ.coeff d)) * pderiv 7 P = 0 := by linear_combination -htop
      have h0 := (mul_eq_zero.mp hmul).resolve_right hpd7_ne
      rw [map_neg]; linear_combination h0
    have hd1_eq : d - 1 = (d - 2) + 1 := by omega
    have hsub := congrArg (coeff7 (d - 1)) hU'_eq
    rw [hcoeff7_sub, hcoeff7_zero_of_lt (d - 1) G (by omega), zero_sub,
      hcoeff7_mul_no7 (d - 1) (evalX 7 φ) (pderiv 7 P) hpd7_deg7, hcoeff7_evalX,
      hd1_eq, hcoeff7_mul_P (d - 2) U', ← hd1_eq, hU_top] at hsub
    -- `(coeff7 (d - 2) U' + C (φ.coeff (d - 1))) * pderiv 7 P = C (φ.coeff d) * evalVarZero 7 P`!
    have hrel : (coeff7 (d - 2) U' + C (φ.coeff (d - 1))) * pderiv 7 P =
        C (φ.coeff d) * evalVarZero 7 P := by
      rw [map_neg] at hsub; linear_combination -hsub
    have hφd_ne : φ.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hφ_ne
    have hpd7_dvd_B : pderiv 7 P ∣ evalVarZero 7 P :=
      ⟨C (φ.coeff d)⁻¹ * (coeff7 (d - 2) U' + C (φ.coeff (d - 1))), by
        have h1 := congrArg (C (φ.coeff d)⁻¹ * ·) hrel.symm
        simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hφd_ne, map_one, one_mul] at h1
        linear_combination h1⟩
    have hpd7_dvd_P : pderiv 7 P ∣ P := by
      conv_rhs => rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)]
      exact dvd_add (dvd_mul_right _ _) hpd7_dvd_B
    -- Since `7 ∉ (pderiv 7 P).vars`, `pderiv 7 P` must be a UNIT (`C c`, `c ≠ 0`)!
    have hpd7_unit : IsUnit (pderiv 7 P) := by
      obtain ⟨W, hW⟩ := hpd7_dvd_P
      rcases hirr.isUnit_or_isUnit hW with hu | hWu
      · exact hu
      · exfalso
        have hW0 : W.vars = ∅ := vars_eq_empty_of_isUnit hWu
        have h7P : (7 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 7
        rw [hW] at h7P
        rcases Finset.mem_union.mp (vars_mul _ _ h7P) with h1 | h2
        · exact notMem_vars_pderiv_of_deg_le_one (hMA 7) h1
        · rw [hW0] at h2; exact Finset.notMem_empty 7 h2
    -- Then `evalVarZero 7 P` has `degreeOf 0 = 1`, while LHS of `hrel` has `degreeOf 0 = 0`!
    have hpd7_deg0 : (pderiv 7 P).degreeOf 0 = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (by rw [vars_eq_empty_of_isUnit hpd7_unit]; simp))
    have hB_deg0 : (evalVarZero 7 P).degreeOf 0 = 1 := by
      have hP0 : P.degreeOf 0 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 0)
      have h1 : P.degreeOf 0 ≤ max ((pderiv 7 P * X 7).degreeOf 0) ((evalVarZero 7 P).degreeOf 0) := by
        conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)]
        exact degreeOf_add_le 0 _ _
      have h2 : (pderiv 7 P * X 7).degreeOf 0 = 0 := Nat.eq_zero_of_le_zero
        ((degreeOf_mul_le 0 _ _).trans (by rw [hpd7_deg0, degreeOf_X]; simp))
      have h3 : (evalVarZero 7 P).degreeOf 0 ≤ 1 := by
        have hle := hMA 0
        rw [degreeOf_eq_sup] at hle ⊢
        refine Finset.sup_le fun m hm ↦ ?_
        have hnz := mem_support_iff.mp hm; rw [coeff_evalVarZero] at hnz
        split_ifs at hnz with hm7
        · exact (Finset.le_sup (f := fun e : Fin 8 →₀ ℕ ↦ e 0) (mem_support_iff.mpr hnz)).trans hle
        · exact absurd rfl hnz
      omega
    have hcU_deg0 : (coeff7 (d - 2) U').degreeOf 0 = 0 := by
      rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he ↦ ?_)
      have hnz := mem_support_iff.mp he; rw [hcoeff7_eq] at hnz
      split_ifs at hnz with he7
      · have hle := (degreeOf_eq_sup 0 U' ▸ Finset.le_sup (f := fun m : Fin 8 →₀ ℕ ↦ m 0)
          (mem_support_iff.mpr hnz)).trans hU'_deg0.le
        simpa using hle
      · exact absurd rfl hnz
    have hLHS_deg0 : ((coeff7 (d - 2) U' + C (φ.coeff (d - 1))) * pderiv 7 P).degreeOf 0 = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_mul_le 0 _ _).trans (by
        rw [hpd7_deg0, add_zero]
        exact (degreeOf_add_le 0 _ _).trans (max_le hcU_deg0.le (by simp))))
    have hRHS_deg0 : (C (φ.coeff d) * evalVarZero 7 P).degreeOf 0 = 1 := by
      have hB_ne : evalVarZero 7 P ≠ 0 := fun h0 ↦ by rw [h0, degreeOf_zero] at hB_deg0; omega
      rw [degreeOf_mul_eq_add (C_ne_zero.mpr hφd_ne) hB_ne, degreeOf_C, zero_add, hB_deg0]
    rw [hrel] at hLHS_deg0; omega
  exact ⟨φ, hφ_deg, ⟨U', by rw [hU'_eq]⟩⟩

/-! ## §3. 4-Cube Lie Symmetries `V_0`, `V_0^rev`, `V_mix` & Wronskian Alignment -/

set_option maxHeartbeats 800000 in
/-- General Lie commutator divisibility: if two polynomial vector fields `V(F) = ∑_v a_v ∂_v F`
and `W(F) = ∑_v b_v ∂_v F` satisfy `P ∣ V(P)` and `P ∣ W(P)`, then `P ∣ [V, W](P)`. -/
theorem commutator_dvd_of_dvd {P : MvPolynomial (Fin 8) K}
    {a b : Fin 8 → MvPolynomial (Fin 8) K}
    (hV : P ∣ ∑ v : Fin 8, a v * pderiv v P)
    (hW : P ∣ ∑ v : Fin 8, b v * pderiv v P) :
    P ∣ ∑ v : Fin 8,
      ((∑ u : Fin 8, a u * pderiv u (b v)) - (∑ u : Fin 8, b u * pderiv u (a v))) * pderiv v P := by
  obtain ⟨LV, hLV⟩ := hV
  obtain ⟨LW, hLW⟩ := hW
  let D (c : Fin 8 → MvPolynomial (Fin 8) K) (F : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
    ∑ v : Fin 8, c v * pderiv v F
  have hD_add : ∀ c F G, D c (F + G) = D c F + D c G := fun c F G ↦ by
    simp only [D, map_add, mul_add, Finset.sum_add_distrib]
  have hD_mul : ∀ c F G, D c (F * G) = D c F * G + F * D c G := fun c F G ↦ by
    simp only [D, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum]
    rw [add_comm]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun v _ ↦ by ring)
      (Finset.sum_congr rfl fun v _ ↦ by ring)
  have hpderiv_comm : ∀ (u v : Fin 8) (F : MvPolynomial (Fin 8) K),
      pderiv u (pderiv v F) = pderiv v (pderiv u F) := by
    intro u v F
    induction F using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial s a =>
      ext m
      simp only [coeff_pderiv, coeff_monomial]
      have hcomm : m + Finsupp.single u 1 + Finsupp.single v 1 = m + Finsupp.single v 1 + Finsupp.single u 1 := by
        rw [add_right_comm]
      by_cases hu : u = v
      · subst hu; rfl
      · by_cases h1 : s = m + Finsupp.single u 1 + Finsupp.single v 1
        · rw [if_pos h1, if_pos (h1.trans hcomm)]
          simp only [Finsupp.add_apply, Finsupp.single_apply, hu, Ne.symm hu, ↓reduceIte, add_zero]
          ring
        · rw [if_neg h1, if_neg (fun h ↦ h1 (h.trans hcomm.symm))]
          ring
  -- `D a (D b P) - D b (D a P) = ∑_v (D a (b v) - D b (a v)) * ∂_v P` using `hpderiv_comm`!
  have hcomm : D a (D b P) - D b (D a P) =
      ∑ v : Fin 8, (D a (b v) - D b (a v)) * pderiv v P := by
    have hexp : ∀ c d : Fin 8 → MvPolynomial (Fin 8) K,
        D c (D d P) = (∑ v : Fin 8, D c (d v) * pderiv v P) +
          ∑ u : Fin 8, ∑ v : Fin 8, c u * d v * pderiv u (pderiv v P) := fun c d ↦ by
      simp only [D, map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun v u ↦ c u * pderiv u (d v) * pderiv v P)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hexp a b, hexp b a]
    have hsym : ∑ u : Fin 8, ∑ v : Fin 8, a u * b v * pderiv u (pderiv v P) =
        ∑ u : Fin 8, ∑ v : Fin 8, b u * a v * pderiv u (pderiv v P) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hpderiv_comm]; ring
    rw [hsym, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have h1 : D a (D b P) - D b (D a P) = P * (D a LW - D b LV) := by
    change D a (∑ v, b v * pderiv v P) - D b (∑ v, a v * pderiv v P) = _
    rw [hLW, hLV, hD_mul, hD_mul]
    change (∑ v, a v * pderiv v P) * LW + P * D a LW - ((∑ v, b v * pderiv v P) * LV + P * D b LV) = _
    rw [hLV, hLW]; ring
  refine ⟨D a LW - D b LV, ?_⟩
  rw [← h1, hcomm]

/-- **Step 2 (`anti_V0_exists`)**: `U_0` on `C0..C3` propagates to a polynomial Lie symmetry
`V_0 = W_0^y(X_4) ∂_4 + W_0^y(X_5) ∂_5 + W_0^y(X_6) ∂_6 - φ(X_7) ∂_7` with `φ.natDegree ≤ 2`
and `P ∣ V_0(P)`. -/
theorem anti_V0_exists [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    {Q : MvPolynomial (Fin 4) K} {A B : Fin 4 → MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hAB : ∀ m : Fin 4, PolyMA (A m) ∧ PolyMA (B m))
    (hvarsAB : ∀ m : Fin 4, (A m).vars ⊆ antiSlots m ∧ (B m).vars ⊆ antiSlots m)
    (hP : P = eval4Hom Q A B) :
    ∃ φ : Polynomial K, φ.natDegree ≤ 2 ∧
      P ∣ (evalX 4 (antiWY 0 A B) * pderiv 4 P + evalX 5 (antiWY 0 A B) * pderiv 5 P +
        evalX 6 (antiWY 0 A B) * pderiv 6 P - evalX 7 φ * pderiv 7 P) := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  let W0x := antiWX 0 A B
  let W0y := antiWY 0 A B
  obtain ⟨hW0x_ne, hW0y_ne⟩ := anti_wX_wY_ne_zero hirr hMA hvars hAB hvarsAB hP 0
  have hU0_dvd : P ∣ evalX 0 W0x * pderiv 0 P - evalX 7 W0y * pderiv 7 P := by
    rw [hP]; exact anti_U_dvd hAB hvarsAB 0
  -- Evaluate `U_0(P)` on `C0..C3` to compute `∂_0 (solCoord P (11 + ℓ))`!
  have hW0x_ev_ne : Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) W0x ≠ 0 := by
    have h1 : aeval (cubeRestrict P 0) (evalX 0 W0x) =
        Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) W0x := by
      rw [aeval_evalX]; rfl
    rw [← h1]
    refine aeval_cubeRestrict_ne_zero_of_notMem (v := 7) hirr hMA hvars hGA 0
      (mt (evalX_eq_zero_iff 0 W0x).mp hW0x_ne) ?_
    intro hmem; have := vars_evalX_subset 0 W0x hmem; simp at this
  have hd0_low : ∀ ℓ : Fin 4,
      Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) W0x *
        pderivFrac 0 (solCoord P ⟨11 + ℓ.val, by omega⟩) =
      -Polynomial.aeval (solCoord P ⟨11 + ℓ.val, by omega⟩) W0y := by
    intro ℓ
    have hchain := congrArg (pderivFrac 0) (aeval_cubeRestrict_eq_zero hMA hGA ⟨ℓ.val, by omega⟩)
    rw [pderivFrac_aeval, pderivFrac_zero] at hchain
    have hinit : ∀ s : Fin 8, s ≠ 0 → s ≠ 7 →
        pderivFrac 0 (cubeRestrict P ⟨ℓ.val, by omega⟩ s) = 0 := fun s hs0 hs7 ↦ by
      rw [cubeRestrict_lower_ne_seven P ℓ hs7, pderivFrac_X, if_neg]
      fin_cases ℓ <;> fin_cases s <;> first | exact absurd rfl hs0 | exact absurd rfl hs7 | decide
    have hc0 : pderivFrac 0 (cubeRestrict P ⟨ℓ.val, by omega⟩ 0) = 1 := by
      have : cubeRestrict P ⟨ℓ.val, by omega⟩ 0 = toRat (X 0 : MvPolynomial (Fin 11) K) := by
        fin_cases ℓ <;> rfl
      rw [this, pderivFrac_X, if_pos rfl]
    have hc7 : cubeRestrict P ⟨ℓ.val, by omega⟩ 7 = solCoord P ⟨11 + ℓ.val, by omega⟩ := by
      fin_cases ℓ <;> rfl
    have hsum : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 0 P) +
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 7 P) *
          pderivFrac 0 (solCoord P ⟨11 + ℓ.val, by omega⟩) = 0 := by
      rw [Fin.sum_univ_eight] at hchain
      simp only [hc0, mul_one, hinit 1 (by decide) (by decide), hinit 2 (by decide) (by decide),
        hinit 3 (by decide) (by decide), hinit 4 (by decide) (by decide),
        hinit 5 (by decide) (by decide), hinit 6 (by decide) (by decide),
        mul_zero, add_zero, hc7] at hchain
      exact hchain
    obtain ⟨L0, hL0⟩ := hU0_dvd
    have hU0_ev := congrArg (aeval (cubeRestrict P ⟨ℓ.val, by omega⟩)) hL0
    rw [map_mul, aeval_cubeRestrict_eq_zero hMA hGA ⟨ℓ.val, by omega⟩, zero_mul] at hU0_ev
    simp only [map_sub, map_mul, aeval_evalX, hc7] at hU0_ev
    have hc0_eq : cubeRestrict P ⟨ℓ.val, by omega⟩ 0 = toRat (X 0 : MvPolynomial (Fin 11) K) := by
      fin_cases ℓ <;> rfl
    rw [hc0_eq] at hU0_ev
    have hpd7_ne := gradP_ne_zero hirr hMA hvars hGA ⟨ℓ.val, by omega⟩ 7
    have hmul : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 7 P) *
        (Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) W0x *
          pderivFrac 0 (solCoord P ⟨11 + ℓ.val, by omega⟩) +
          Polynomial.aeval (solCoord P ⟨11 + ℓ.val, by omega⟩) W0y) = 0 := by
      linear_combination Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) W0x * hsum - hU0_ev
    have := (mul_eq_zero.mp hmul).resolve_left hpd7_ne
    linear_combination this
  -- Differentiate `C4..C7` w.r.t. `0`!
  let G := evalX 4 W0y * pderiv 4 P + evalX 5 W0y * pderiv 5 P + evalX 6 W0y * pderiv 6 P
  have hup_eq : ∀ i : Fin 4,
      aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) G /
        aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 7 P) =
      Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) W0x * pderivFrac 0 (solCoord P 15) := by
    intro i
    have hchain := congrArg (pderivFrac 0) (aeval_cubeRestrict_eq_zero hMA hGA ⟨4 + i.val, by omega⟩)
    rw [pderivFrac_aeval, pderivFrac_zero] at hchain
    have hraw0 : ∀ s : Fin 8, s.val < 4 → pderivFrac 0 (cubeRestrict P ⟨4 + i.val, by omega⟩ s) = 0 := by
      intro s hs
      have hs' : s = ⟨(⟨s.val, hs⟩ : Fin 4).val, by omega⟩ := by ext; rfl
      rw [hs', cubeRestrict_upper_raw, pderivFrac_X, if_neg]
      have hnot0 : ∀ (i0 : Fin 4) (s0 : Fin 4), upperRaw i0 s0 ≠ 0 := by decide
      exact hnot0 i ⟨s.val, hs⟩
    have hsum : aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 4 P) *
          pderivFrac 0 (cubeRestrict P ⟨4 + i.val, by omega⟩ 4) +
        aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 5 P) *
          pderivFrac 0 (cubeRestrict P ⟨4 + i.val, by omega⟩ 5) +
        aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 6 P) *
          pderivFrac 0 (cubeRestrict P ⟨4 + i.val, by omega⟩ 6) +
        aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 7 P) * pderivFrac 0 (solCoord P 15) = 0 := by
      rw [Fin.sum_univ_eight] at hchain
      simp only [hraw0 0 (by decide), hraw0 1 (by decide), hraw0 2 (by decide), hraw0 3 (by decide),
        mul_zero, zero_add, add_zero, cubeRestrict_upper_seven] at hchain
      linear_combination hchain
    have hlow_term : ∀ k : Fin 3,
        Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) W0x *
          pderivFrac 0 (cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨4 + k.val, by omega⟩) =
        -Polynomial.aeval (cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨4 + k.val, by omega⟩) W0y := fun k ↦ by
      rw [cubeRestrict_upper_low]; exact hd0_low (upperLow i k)
    have hpd7_ne : aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 7 P) ≠ 0 :=
      gradP_ne_zero hirr hMA hvars hGA ⟨4 + i.val, by omega⟩ 7
    rw [div_eq_iff hpd7_ne]
    simp only [G, map_add, map_mul, aeval_evalX]
    have h0 : Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) W0x *
        pderivFrac 0 (cubeRestrict P ⟨4 + i.val, by omega⟩ 4) =
        -Polynomial.aeval (cubeRestrict P ⟨4 + i.val, by omega⟩ 4) W0y := hlow_term 0
    have h1 : Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) W0x *
        pderivFrac 0 (cubeRestrict P ⟨4 + i.val, by omega⟩ 5) =
        -Polynomial.aeval (cubeRestrict P ⟨4 + i.val, by omega⟩ 5) W0y := hlow_term 1
    have h2 : Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) W0x *
        pderivFrac 0 (cubeRestrict P ⟨4 + i.val, by omega⟩ 6) =
        -Polynomial.aeval (cubeRestrict P ⟨4 + i.val, by omega⟩ 6) W0y := hlow_term 2
    linear_combination -Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) W0x * hsum +
      aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 4 P) * h0 +
      aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 5 P) * h1 +
      aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 6 P) * h2
  have hP_ndvd_pd7 : ¬ P ∣ pderiv 7 P := fun ⟨U, hU⟩ ↦ by
    have hpd_ne : pderiv 7 P ≠ 0 := fun h0 ↦
      notMem_vars_of_pderiv_eq_zero h0 (by rw [hvars]; exact mem_univ 7)
    have hU0 : U ≠ 0 := fun h0 ↦ hpd_ne (by rw [hU, h0, mul_zero])
    have hd := congrArg (degreeOf 7) hU
    rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hd
    have hpd0 : (pderiv 7 P).degreeOf 7 = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hMA 7)))
    have hP7 : P.degreeOf 7 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 7)
    omega
  obtain ⟨N, D, hD, hdvd⟩ := upper_ratio_depends_only_on_x7 hirr hMA hvars hGA hP_ndvd_pd7
    (fun i ↦ (hup_eq 0).trans (hup_eq i).symm)
  have hG0 : G.degreeOf 0 ≤ 1 := by
    have hterm : ∀ v : Fin 8, v ≠ 0 → (evalX v W0y * pderiv v P).degreeOf 0 ≤ 1 := fun v hv ↦
      (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_evalX_of_ne hv.symm, zero_add]; exact (degreeOf_pderiv_le_self v 0 P).trans (hMA 0))
    exact (degreeOf_add_le 0 _ _).trans (max_le ((degreeOf_add_le 0 _ _).trans
      (max_le (hterm 4 (by decide)) (hterm 5 (by decide)))) (hterm 6 (by decide)))
  have hG7 : G.degreeOf 7 ≤ 1 := by
    have hterm : ∀ v : Fin 8, v ≠ 7 → (evalX v W0y * pderiv v P).degreeOf 7 ≤ 1 := fun v hv ↦
      (degreeOf_mul_le 7 _ _).trans (by rw [degreeOf_evalX_of_ne hv.symm, zero_add]; exact (degreeOf_pderiv_le_self v 7 P).trans (hMA 7))
    exact (degreeOf_add_le 7 _ _).trans (max_le ((degreeOf_add_le 7 _ _).trans
      (max_le (hterm 4 (by decide)) (hterm 5 (by decide)))) (hterm 6 (by decide)))
  exact poly_div_clear_of_dvd_deriv hirr hMA hvars hG0 hG7 hD hdvd

set_option maxHeartbeats 1200000 in
/-- **Step 3a (`anti_wronsk_align_y`)**: from `V_0` and `[V_0, U_k]`, every `antiWY k A B` (`k = 0..3`)
and `φ` are scalar multiples of `antiWY 0 A B`. -/
theorem anti_wronsk_align_y [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    {Q : MvPolynomial (Fin 4) K} {A B : Fin 4 → MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hAB : ∀ m : Fin 4, PolyMA (A m) ∧ PolyMA (B m))
    (hvarsAB : ∀ m : Fin 4, (A m).vars ⊆ antiSlots m ∧ (B m).vars ⊆ antiSlots m)
    (hP : P = eval4Hom Q A B) :
    ∃ c0 : K,
      P ∣ (evalX 4 (antiWY 0 A B) * pderiv 4 P + evalX 5 (antiWY 0 A B) * pderiv 5 P +
        evalX 6 (antiWY 0 A B) * pderiv 6 P - evalX 7 (Polynomial.C c0 * antiWY 0 A B) * pderiv 7 P) ∧
      ∀ k : Fin 4, ∃ lam : K, lam ≠ 0 ∧ antiWY k A B = Polynomial.C lam * antiWY 0 A B := by
  obtain ⟨φ, -, hV0⟩ := anti_V0_exists hirr hMA hvars hGA hAB hvarsAB hP
  let W0 := antiWY 0 A B
  have hW0_ne : W0 ≠ 0 := (anti_wX_wY_ne_zero hirr hMA hvars hAB hvarsAB hP 0).2
  have hP_ndvd_pd : ∀ v : Fin 8, ¬ P ∣ pderiv v P := fun v ⟨U, hU⟩ ↦ by
    have hpd_ne : pderiv v P ≠ 0 := fun h0 ↦
      notMem_vars_of_pderiv_eq_zero h0 (by rw [hvars]; exact mem_univ v)
    have hU0 : U ≠ 0 := fun h0 ↦ hpd_ne (by rw [hU, h0, mul_zero])
    have hd := congrArg (degreeOf v) hU
    rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hd
    have hpd0 : (pderiv v P).degreeOf v = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hMA v)))
    have hPv : P.degreeOf v = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ v)
    omega
  have hP_ndvd_evalX : ∀ (v : Fin 8) (p : Polynomial K), p ≠ 0 → ¬ P ∣ evalX v p := fun v p hp ⟨U, hU⟩ ↦ by
    obtain ⟨w, hw⟩ : ∃ w : Fin 8, w ≠ v := by
      fin_cases v <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩;
        exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    have hU0 : U ≠ 0 := fun h0 ↦ (mt (evalX_eq_zero_iff v p).mp hp) (by rw [hU, h0, mul_zero])
    have hd := congrArg (degreeOf w) hU
    rw [degreeOf_mul_eq_add hirr.ne_zero hU0, degreeOf_evalX_of_ne hw] at hd
    have hPw : P.degreeOf w = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ w)
    omega
  -- Helper: `[V_0, U_k]` produces a single-term derivation `evalX j (W_k^y * f' - f * (W_k^y)') * ∂_j P`!
  have hcomm_k : ∀ k : Fin 4,
      let j := (antiPair k).2
      let f := if k = 0 then -φ else W0
      f * Polynomial.derivative (antiWY k A B) = antiWY k A B * Polynomial.derivative f := by
    intro k
    let a : Fin 8 → MvPolynomial (Fin 8) K :=
      ![0, 0, 0, 0, evalX 4 W0, evalX 5 W0, evalX 6 W0, -evalX 7 φ]
    let b : Fin 8 → MvPolynomial (Fin 8) K := fun v ↦
      if v = (antiPair k).1 then evalX (antiPair k).1 (antiWX k A B)
      else if v = (antiPair k).2 then -evalX (antiPair k).2 (antiWY k A B) else 0
    have hV : P ∣ ∑ v : Fin 8, a v * pderiv v P := by
      have : ∑ v : Fin 8, a v * pderiv v P =
          evalX 4 W0 * pderiv 4 P + evalX 5 W0 * pderiv 5 P + evalX 6 W0 * pderiv 6 P -
            evalX 7 φ * pderiv 7 P := by
        rw [Fin.sum_univ_eight]; simp [a]; ring
      rw [this]; exact hV0
    have hW : P ∣ ∑ v : Fin 8, b v * pderiv v P := by
      have : ∑ v : Fin 8, b v * pderiv v P =
          evalX (antiPair k).1 (antiWX k A B) * pderiv (antiPair k).1 P -
            evalX (antiPair k).2 (antiWY k A B) * pderiv (antiPair k).2 P := by
        fin_cases k <;> (rw [Fin.sum_univ_eight]; simp [b, antiPair]; ring)
      rw [this, hP]; exact anti_U_dvd hAB hvarsAB k
    have hc := commutator_dvd_of_dvd hV hW
    -- Compute the commutator explicitly for each `k ∈ {0, 1, 2, 3}`!
    have hsingle : P ∣ evalX (antiPair k).2
        ((if k = 0 then -φ else W0) * Polynomial.derivative (antiWY k A B) -
          antiWY k A B * Polynomial.derivative (if k = 0 then -φ else W0)) *
        pderiv (antiPair k).2 P := by
      suffices heq : (∑ v : Fin 8,
          ((∑ u : Fin 8, a u * pderiv u (b v)) - (∑ u : Fin 8, b u * pderiv u (a v))) * pderiv v P) =
          -(evalX (antiPair k).2
            ((if k = 0 then -φ else W0) * Polynomial.derivative (antiWY k A B) -
              antiWY k A B * Polynomial.derivative (if k = 0 then -φ else W0)) *
            pderiv (antiPair k).2 P) by
        rw [heq] at hc; exact dvd_neg.mp hc
      have hev7_neg : ∀ p : Polynomial K, evalX 7 (-p) = -evalX 7 p := fun p ↦ by simp [evalX]
      fin_cases k <;>
        (simp [Fin.sum_univ_eight, a, b, antiPair, pderiv_evalX_self, pderiv_evalX_of_ne,
          evalX_add, evalX_sub, evalX_mul, hev7_neg]; ring)
    have hw_zero : (if k = 0 then -φ else W0) * Polynomial.derivative (antiWY k A B) -
        antiWY k A B * Polynomial.derivative (if k = 0 then -φ else W0) = 0 := by
      by_contra hne
      rcases hirr.prime.dvd_or_dvd hsingle with h1 | h2
      · exact hP_ndvd_evalX (antiPair k).2 _ hne h1
      · exact hP_ndvd_pd (antiPair k).2 h2
    exact sub_eq_zero.mp hw_zero
  obtain ⟨c0', hc0'⟩ := poly_prop_of_wronsk_zero hW0_ne (by
    have h0 := hcomm_k 0; simp only [↓reduceIte] at h0
    change antiWY 0 A B * Polynomial.derivative φ = φ * Polynomial.derivative (antiWY 0 A B)
    rw [Polynomial.derivative_neg] at h0; linear_combination h0)
  refine ⟨c0', by rw [← hc0']; exact hV0, fun k ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨1, one_ne_zero, by simp [W0]⟩
  · have hk := hcomm_k k; simp only [hk0, ↓reduceIte] at hk
    obtain ⟨lam, hlam⟩ := poly_prop_of_wronsk_zero hW0_ne hk
    have hlam_ne : lam ≠ 0 := fun h0 ↦
      (anti_wX_wY_ne_zero hirr hMA hvars hAB hvarsAB hP k).2 (by rw [hlam, h0, map_zero, zero_mul])
    exact ⟨lam, hlam_ne, hlam⟩

set_option maxHeartbeats 1200000 in
/-- **Step 3b (`anti_Vmix_exists` & `anti_wronsk_x_prop_y`)**: the derivation
`D = ∑_{u=5..10} W_0^y(x_u) ∂_u` propagates `V_0` from `C0..C3` to `C4..C7`, giving
`V_mix = W_0^y(X_1) ∂_1 + W_0^y(X_2) ∂_2 + W_0^y(X_3) ∂_3 - η(X_7) ∂_7`, whose commutator
`[V_mix, U_1]` proves `W_1^x ∝ W_0^y`, and together with `revPoly` gives full alignment
`antiWX k A B ∝ antiWY 0 A B` and `antiWY k A B ∝ antiWY 0 A B` for ALL `k : Fin 4`! -/
theorem anti_wronsk_full_align [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    {Q : MvPolynomial (Fin 4) K} {A B : Fin 4 → MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hAB : ∀ m : Fin 4, PolyMA (A m) ∧ PolyMA (B m))
    (hvarsAB : ∀ m : Fin 4, (A m).vars ⊆ antiSlots m ∧ (B m).vars ⊆ antiSlots m)
    (hP : P = eval4Hom Q A B) :
    ∃ (c0 : K),
      P ∣ (evalX 4 (antiWY 0 A B) * pderiv 4 P + evalX 5 (antiWY 0 A B) * pderiv 5 P +
        evalX 6 (antiWY 0 A B) * pderiv 6 P - evalX 7 (Polynomial.C c0 * antiWY 0 A B) * pderiv 7 P) ∧
      (∀ k : Fin 4, ∃ lam : K, lam ≠ 0 ∧ antiWY k A B = Polynomial.C lam * antiWY 0 A B) ∧
      (∀ k : Fin 4, ∃ mu : K, mu ≠ 0 ∧ antiWX k A B = Polynomial.C mu * antiWY 0 A B) := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨c0, hV0, halignY⟩ := anti_wronsk_align_y hirr hMA hvars hGA hAB hvarsAB hP
  let W0 := antiWY 0 A B
  have hW0_ne : W0 ≠ 0 := (anti_wX_wY_ne_zero hirr hMA hvars hAB hvarsAB hP 0).2
  -- Step 3b-i: Define the derivation `D f := ∑ u ∈ {5,6,7,8,9,10}, W0(x_u) * pderivFrac u f` on `RatF (Fin 11) K`!
  let S510 : Finset (Fin 11) := {5, 6, 7, 8, 9, 10}
  let D (f : RatF (Fin 11) K) : RatF (Fin 11) K :=
    ∑ u ∈ S510, Polynomial.aeval (toRat (X u : MvPolynomial (Fin 11) K)) W0 * pderivFrac u f
  have hD_zero : D 0 = 0 := by simp [D, pderivFrac_zero]
  have hD_aeval : ∀ (g : Fin 8 → RatF (Fin 11) K) (F : MvPolynomial (Fin 8) K),
      D (aeval g F) = ∑ s : Fin 8, aeval g (pderiv s F) * D (g s) := fun g F ↦ by
    simp only [D, pderivFrac_aeval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  have hD_X : ∀ v : Fin 11,
      D (toRat (X v : MvPolynomial (Fin 11) K)) =
        if v ∈ S510 then Polynomial.aeval (toRat (X v : MvPolynomial (Fin 11) K)) W0 else 0 := fun v ↦ by
    dsimp only [D]
    by_cases hv : v ∈ S510
    · rw [if_pos hv, Finset.sum_eq_single v]
      · simp [pderivFrac_X]
      · intro u _ huv; simp [pderivFrac_X, Ne.symm huv]
      · intro h; exact absurd hv h
    · rw [if_neg hv]
      exact Finset.sum_eq_zero fun u hu ↦ by
        simp [pderivFrac_X, show v ≠ u from fun h ↦ hv (h ▸ hu)]
  -- On `C0..C3`, `D (solCoord P (11 + ℓ)) = -c0 * W0 (solCoord P (11 + ℓ))`!
  have hD_low : ∀ ℓ : Fin 4,
      D (solCoord P ⟨11 + ℓ.val, by omega⟩) =
        -algebraMap K _ c0 * Polynomial.aeval (solCoord P ⟨11 + ℓ.val, by omega⟩) W0 := by
    intro ℓ
    have hchain := congrArg D (aeval_cubeRestrict_eq_zero hMA hGA ⟨ℓ.val, by omega⟩)
    rw [hD_aeval, hD_zero] at hchain
    have hlow_in : ∀ s : Fin 8, s.val < 4 → D (cubeRestrict P ⟨ℓ.val, by omega⟩ s) = 0 := fun s hs ↦ by
      rw [cubeRestrict_lower_ne_seven P ℓ (by omega), hD_X, if_neg]
      fin_cases ℓ <;> fin_cases s <;> first | exact absurd hs (by decide) | decide
    have hmid_in : ∀ s : Fin 8, 4 ≤ s.val → s.val < 7 →
        D (cubeRestrict P ⟨ℓ.val, by omega⟩ s) =
          Polynomial.aeval (cubeRestrict P ⟨ℓ.val, by omega⟩ s) W0 := fun s h4 h7 ↦ by
      rw [cubeRestrict_lower_ne_seven P ℓ (by omega), hD_X, if_pos]
      fin_cases ℓ <;> fin_cases s <;> first | exact absurd h4 (by decide) | exact absurd h7 (by decide) | decide
    have hc7 : cubeRestrict P ⟨ℓ.val, by omega⟩ 7 = solCoord P ⟨11 + ℓ.val, by omega⟩ := by
      fin_cases ℓ <;> rfl
    have hsum : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 4 P) *
          Polynomial.aeval (cubeRestrict P ⟨ℓ.val, by omega⟩ 4) W0 +
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 5 P) *
          Polynomial.aeval (cubeRestrict P ⟨ℓ.val, by omega⟩ 5) W0 +
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 6 P) *
          Polynomial.aeval (cubeRestrict P ⟨ℓ.val, by omega⟩ 6) W0 +
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 7 P) *
          D (solCoord P ⟨11 + ℓ.val, by omega⟩) = 0 := by
      rw [Fin.sum_univ_eight] at hchain
      simp only [hlow_in 0 (by decide), hlow_in 1 (by decide), hlow_in 2 (by decide),
        hlow_in 3 (by decide), hmid_in 4 (by decide) (by decide),
        hmid_in 5 (by decide) (by decide), hmid_in 6 (by decide) (by decide),
        mul_zero, zero_add, add_zero, hc7] at hchain
      linear_combination hchain
    obtain ⟨L, hL⟩ := hV0
    have hV0_ev := congrArg (aeval (cubeRestrict P ⟨ℓ.val, by omega⟩)) hL
    rw [map_mul, aeval_cubeRestrict_eq_zero hMA hGA ⟨ℓ.val, by omega⟩, zero_mul] at hV0_ev
    simp only [map_sub, map_add, map_mul, evalX_mul, evalX_C, aeval_C, aeval_evalX, hc7] at hV0_ev
    have hpd7_ne := gradP_ne_zero hirr hMA hvars hGA ⟨ℓ.val, by omega⟩ 7
    have hmul : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 7 P) *
        (D (solCoord P ⟨11 + ℓ.val, by omega⟩) +
          algebraMap K _ c0 * Polynomial.aeval (solCoord P ⟨11 + ℓ.val, by omega⟩) W0) = 0 := by
      linear_combination hsum - hV0_ev
    have := (mul_eq_zero.mp hmul).resolve_left hpd7_ne
    linear_combination this
  -- On `C4..C7`, `D` gives `G_mix / ∂_7 P = c0^2 * W0(x_15) - D(x_15)` (same on all 4 upper cubes!)!
  let Gmix := evalX 1 W0 * pderiv 1 P + evalX 2 W0 * pderiv 2 P + evalX 3 W0 * pderiv 3 P
  have hup_mix : ∀ i : Fin 4,
      aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) Gmix /
        aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 7 P) =
      algebraMap K _ (c0 ^ 2) * Polynomial.aeval (solCoord P 15) W0 - D (solCoord P 15) := by
    intro i
    have hchain := congrArg D (aeval_cubeRestrict_eq_zero hMA hGA ⟨4 + i.val, by omega⟩)
    rw [hD_aeval, hD_zero] at hchain
    have hraw0 : D (cubeRestrict P ⟨4 + i.val, by omega⟩ 0) = 0 := by
      rw [show (0 : Fin 8) = ⟨(0 : Fin 4).val, by omega⟩ from rfl, cubeRestrict_upper_raw, hD_X, if_neg]
      fin_cases i <;> decide
    have hraw123 : ∀ s : Fin 3,
        D (cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨s.val + 1, by omega⟩) =
          Polynomial.aeval (cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨s.val + 1, by omega⟩) W0 := fun s ↦ by
      rw [show (⟨s.val + 1, by omega⟩ : Fin 8) = ⟨(⟨s.val + 1, by omega⟩ : Fin 4).val, by omega⟩ from rfl,
        cubeRestrict_upper_raw, hD_X, if_pos]
      fin_cases i <;> fin_cases s <;> decide
    have hlow_term : ∀ k : Fin 3,
        D (cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨4 + k.val, by omega⟩) =
          -algebraMap K _ c0 * Polynomial.aeval (cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨4 + k.val, by omega⟩) W0 := fun k ↦ by
      rw [cubeRestrict_upper_low]; exact hD_low (upperLow i k)
    obtain ⟨L, hL⟩ := hV0
    have hV0_ev := congrArg (aeval (cubeRestrict P ⟨4 + i.val, by omega⟩)) hL
    rw [map_mul, aeval_cubeRestrict_eq_zero hMA hGA ⟨4 + i.val, by omega⟩, zero_mul] at hV0_ev
    simp only [map_sub, map_add, map_mul, evalX_mul, evalX_C, aeval_C, aeval_evalX,
      cubeRestrict_upper_seven] at hV0_ev
    have hpd7_ne : aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 7 P) ≠ 0 :=
      gradP_ne_zero hirr hMA hvars hGA ⟨4 + i.val, by omega⟩ 7
    rw [div_eq_iff hpd7_ne]
    rw [Fin.sum_univ_eight] at hchain
    have hr1 : D (cubeRestrict P ⟨4 + i.val, by omega⟩ 1) =
        Polynomial.aeval (cubeRestrict P ⟨4 + i.val, by omega⟩ 1) W0 := hraw123 0
    have hr2 : D (cubeRestrict P ⟨4 + i.val, by omega⟩ 2) =
        Polynomial.aeval (cubeRestrict P ⟨4 + i.val, by omega⟩ 2) W0 := hraw123 1
    have hr3 : D (cubeRestrict P ⟨4 + i.val, by omega⟩ 3) =
        Polynomial.aeval (cubeRestrict P ⟨4 + i.val, by omega⟩ 3) W0 := hraw123 2
    have hl4 : D (cubeRestrict P ⟨4 + i.val, by omega⟩ 4) =
        -algebraMap K _ c0 * Polynomial.aeval (cubeRestrict P ⟨4 + i.val, by omega⟩ 4) W0 := hlow_term 0
    have hl5 : D (cubeRestrict P ⟨4 + i.val, by omega⟩ 5) =
        -algebraMap K _ c0 * Polynomial.aeval (cubeRestrict P ⟨4 + i.val, by omega⟩ 5) W0 := hlow_term 1
    have hl6 : D (cubeRestrict P ⟨4 + i.val, by omega⟩ 6) =
        -algebraMap K _ c0 * Polynomial.aeval (cubeRestrict P ⟨4 + i.val, by omega⟩ 6) W0 := hlow_term 2
    simp only [hraw0, hr1, hr2, hr3, hl4, hl5, hl6,
      mul_zero, zero_add, cubeRestrict_upper_seven] at hchain
    simp only [Gmix, map_add, map_mul, aeval_evalX, map_pow]
    linear_combination hchain + algebraMap K _ c0 * hV0_ev
  have hP_ndvd_pd7 : ¬ P ∣ pderiv 7 P := fun ⟨U, hU⟩ ↦ by
    have hpd_ne : pderiv 7 P ≠ 0 := fun h0 ↦
      notMem_vars_of_pderiv_eq_zero h0 (by rw [hvars]; exact mem_univ 7)
    have hU0 : U ≠ 0 := fun h0 ↦ hpd_ne (by rw [hU, h0, mul_zero])
    have hd := congrArg (degreeOf 7) hU
    rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hd
    have hpd0 : (pderiv 7 P).degreeOf 7 = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hMA 7)))
    have hP7 : P.degreeOf 7 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 7)
    omega
  obtain ⟨N, D', hD', hdvd_mix⟩ := upper_ratio_depends_only_on_x7 hirr hMA hvars hGA hP_ndvd_pd7
    (fun i ↦ (hup_mix 0).trans (hup_mix i).symm)
  have hGm0 : Gmix.degreeOf 0 ≤ 1 := by
    have hterm : ∀ v : Fin 8, v ≠ 0 → (evalX v W0 * pderiv v P).degreeOf 0 ≤ 1 := fun v hv ↦
      (degreeOf_mul_le 0 _ _).trans (by rw [degreeOf_evalX_of_ne hv.symm, zero_add]; exact (degreeOf_pderiv_le_self v 0 P).trans (hMA 0))
    exact (degreeOf_add_le 0 _ _).trans (max_le ((degreeOf_add_le 0 _ _).trans
      (max_le (hterm 1 (by decide)) (hterm 2 (by decide)))) (hterm 3 (by decide)))
  have hGm7 : Gmix.degreeOf 7 ≤ 1 := by
    have hterm : ∀ v : Fin 8, v ≠ 7 → (evalX v W0 * pderiv v P).degreeOf 7 ≤ 1 := fun v hv ↦
      (degreeOf_mul_le 7 _ _).trans (by rw [degreeOf_evalX_of_ne hv.symm, zero_add]; exact (degreeOf_pderiv_le_self v 7 P).trans (hMA 7))
    exact (degreeOf_add_le 7 _ _).trans (max_le ((degreeOf_add_le 7 _ _).trans
      (max_le (hterm 1 (by decide)) (hterm 2 (by decide)))) (hterm 3 (by decide)))
  obtain ⟨η, -, hVmix⟩ := poly_div_clear_of_dvd_deriv hirr hMA hvars hGm0 hGm7 hD' hdvd_mix
  -- Step 3b-ii: `[V_mix, U_k]` (`k = 1, 2, 3`) proves `antiWX k A B ∝ W0`!
  have hP_ndvd_pd : ∀ v : Fin 8, ¬ P ∣ pderiv v P := fun v ⟨U, hU⟩ ↦ by
    have hpd_ne : pderiv v P ≠ 0 := fun h0 ↦
      notMem_vars_of_pderiv_eq_zero h0 (by rw [hvars]; exact mem_univ v)
    have hU0 : U ≠ 0 := fun h0 ↦ hpd_ne (by rw [hU, h0, mul_zero])
    have hd := congrArg (degreeOf v) hU
    rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hd
    have hpd0 : (pderiv v P).degreeOf v = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hMA v)))
    have hPv : P.degreeOf v = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ v)
    omega
  have hP_ndvd_evalX : ∀ (v : Fin 8) (p : Polynomial K), p ≠ 0 → ¬ P ∣ evalX v p := fun v p hp ⟨U, hU⟩ ↦ by
    obtain ⟨w, hw⟩ : ∃ w : Fin 8, w ≠ v := by
      fin_cases v <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩;
        exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    have hU0 : U ≠ 0 := fun h0 ↦ (mt (evalX_eq_zero_iff v p).mp hp) (by rw [hU, h0, mul_zero])
    have hd := congrArg (degreeOf w) hU
    rw [degreeOf_mul_eq_add hirr.ne_zero hU0, degreeOf_evalX_of_ne hw] at hd
    have hPw : P.degreeOf w = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ w)
    omega
  have halignX_123 : ∀ k : Fin 4, k ≠ 0 → ∃ mu : K, mu ≠ 0 ∧ antiWX k A B = Polynomial.C mu * W0 := by
    intro k hk0
    let a : Fin 8 → MvPolynomial (Fin 8) K :=
      ![0, evalX 1 W0, evalX 2 W0, evalX 3 W0, 0, 0, 0, -evalX 7 η]
    let b : Fin 8 → MvPolynomial (Fin 8) K := fun v ↦
      if v = (antiPair k).1 then evalX (antiPair k).1 (antiWX k A B)
      else if v = (antiPair k).2 then -evalX (antiPair k).2 (antiWY k A B) else 0
    have hV : P ∣ ∑ v : Fin 8, a v * pderiv v P := by
      have : ∑ v : Fin 8, a v * pderiv v P = Gmix - evalX 7 η * pderiv 7 P := by
        rw [Fin.sum_univ_eight]; simp [a, Gmix]; ring
      rw [this]; exact hVmix
    have hW : P ∣ ∑ v : Fin 8, b v * pderiv v P := by
      have : ∑ v : Fin 8, b v * pderiv v P =
          evalX (antiPair k).1 (antiWX k A B) * pderiv (antiPair k).1 P -
            evalX (antiPair k).2 (antiWY k A B) * pderiv (antiPair k).2 P := by
        fin_cases k <;> (rw [Fin.sum_univ_eight]; simp [b, antiPair]; ring)
      rw [this, hP]; exact anti_U_dvd hAB hvarsAB k
    have hc := commutator_dvd_of_dvd hV hW
    have hsingle : P ∣ evalX (antiPair k).1
        (W0 * Polynomial.derivative (antiWX k A B) - antiWX k A B * Polynomial.derivative W0) *
        pderiv (antiPair k).1 P := by
      suffices heq : (∑ v : Fin 8,
          ((∑ u : Fin 8, a u * pderiv u (b v)) - (∑ u : Fin 8, b u * pderiv u (a v))) * pderiv v P) =
          evalX (antiPair k).1
            (W0 * Polynomial.derivative (antiWX k A B) - antiWX k A B * Polynomial.derivative W0) *
            pderiv (antiPair k).1 P by
        rw [heq] at hc; exact hc
      fin_cases k
      · exact absurd rfl hk0
      · simp [Fin.sum_univ_eight, a, b, antiPair, pderiv_evalX_self, pderiv_evalX_of_ne,
          evalX_sub, evalX_mul]
      · simp [Fin.sum_univ_eight, a, b, antiPair, pderiv_evalX_self, pderiv_evalX_of_ne,
          evalX_sub, evalX_mul]
      · simp [Fin.sum_univ_eight, a, b, antiPair, pderiv_evalX_self, pderiv_evalX_of_ne,
          evalX_sub, evalX_mul]
    have hw_zero : W0 * Polynomial.derivative (antiWX k A B) -
        antiWX k A B * Polynomial.derivative W0 = 0 := by
      by_contra hne
      rcases hirr.prime.dvd_or_dvd hsingle with h1 | h2
      · exact hP_ndvd_evalX (antiPair k).1 _ hne h1
      · exact hP_ndvd_pd (antiPair k).1 h2
    obtain ⟨mu, hmu⟩ := poly_prop_of_wronsk_zero hW0_ne (sub_eq_zero.mp hw_zero)
    have hmu_ne : mu ≠ 0 := fun h0 ↦
      (anti_wX_wY_ne_zero hirr hMA hvars hAB hvarsAB hP k).1 (by rw [hmu, h0, map_zero, zero_mul])
    exact ⟨mu, hmu_ne, hmu⟩
  -- Step 3b-iii: Apply `anti_wronsk_align_y` to `revPoly P` to align `antiWX 0 A B ∝ antiWX 1 A B ∝ W0`!
  have hrev_AB : revPoly P = eval4Hom Q (fun k ↦ revPoly (A k)) (fun k ↦ revPoly (B k)) := by
    rw [hP, revPoly, eval4Hom, eval4Hom, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by simp [map_mul, rename_C, map_prod, revPoly]
  have hrev_MA : ∀ m : Fin 4, PolyMA (revPoly (A m)) ∧ PolyMA (revPoly (B m)) :=
    fun m ↦ ⟨polyMA_revPoly (hAB m).1, polyMA_revPoly (hAB m).2⟩
  have hrev_vars' : ∀ m : Fin 4, (revPoly (A m)).vars ⊆ antiSlots m ∧ (revPoly (B m)).vars ⊆ antiSlots m := by
    have hslot_rev : ∀ (m : Fin 4) (v : Fin 8), v.rev ∈ antiSlots m → v ∈ antiSlots m := by decide
    intro m
    exact ⟨fun v hv ↦ hslot_rev m v ((hvarsAB m).1 (mem_vars_revPoly.mp hv)),
      fun v hv ↦ hslot_rev m v ((hvarsAB m).2 (mem_vars_revPoly.mp hv))⟩
  obtain ⟨-, -, halignY_rev⟩ := anti_wronsk_align_y (irreducible_revPoly hirr) (polyMA_revPoly hMA)
    (vars_revPoly_eq_univ hvars) ((genericAgree_revPoly_iff hirr hMA hvars).mpr hGA)
    hrev_MA hrev_vars' hrev_AB
  have hrev_WY : ∀ k : Fin 4, antiWY k (fun m ↦ revPoly (A m)) (fun m ↦ revPoly (B m)) = antiWX k A B := by
    intro k
    have hpair_rev : ((antiPair k).1).rev = (antiPair k).2 ∧ ((antiPair k).2).rev = (antiPair k).1 := by
      fin_cases k <;> decide
    apply evalX_injective (antiPair k).2
    rw [evalX_antiWY k (hrev_MA k) (hrev_vars' k), ← hpair_rev.1, ← revPoly_evalX,
      evalX_antiWX k (hAB k) (hvarsAB k)]
    have hp1 : pderiv (antiPair k).1 (revPoly (A k)) = revPoly (pderiv (antiPair k).2 (A k)) := by
      rw [revPoly, revPoly, ← hpair_rev.2, rename_pderiv_of_injective Fin.rev_injective]
    have hp2 : pderiv (antiPair k).1 (revPoly (B k)) = revPoly (pderiv (antiPair k).2 (B k)) := by
      rw [revPoly, revPoly, ← hpair_rev.2, rename_pderiv_of_injective Fin.rev_injective]
    rw [hp1, hp2]; simp [revPoly]
  obtain ⟨lam1, hlam1_ne, hlam1⟩ := halignY_rev 1
  rw [hrev_WY 1, hrev_WY 0] at hlam1
  obtain ⟨mu1, hmu1_ne, hmu1⟩ := halignX_123 1 (by decide)
  refine ⟨c0, hV0, halignY, fun k ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨lam1⁻¹ * mu1, mul_ne_zero (inv_ne_zero hlam1_ne) hmu1_ne, ?_⟩
    have h1 := congrArg (Polynomial.C lam1⁻¹ * ·) hlam1
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlam1_ne, map_one, one_mul] at h1
    rw [← h1, hmu1, ← mul_assoc, ← map_mul]
  · exact halignX_123 k hk0

/-! ## §4. Common Möbius Normal Form (`anti_uniform_normal`) -/

/-- Canonical antipodal pair `(A_k, B_k)` for Hyperbolic Case H with sign pattern `s : Fin 4 → Bool`:
* `s k = true`: `(X_{i_k} * X_{j_k}, 1)` (`Y_k = X_{i_k} X_{j_k}`)
* `s k = false`: `(X_{i_k}, X_{j_k})` (`Y_k = X_{i_k} / X_{j_k}`). -/
def antiCanHA (s : Fin 4 → Bool) (k : Fin 4) : MvPolynomial (Fin 8) K :=
  if s k then X (antiPair k).1 * X (antiPair k).2 else X (antiPair k).1

def antiCanHB (s : Fin 4 → Bool) (k : Fin 4) : MvPolynomial (Fin 8) K :=
  if s k then 1 else X (antiPair k).2

/-- Project an antipodal-pair polynomial onto `MvPolynomial (Fin 2) K`. -/
private def projAnti (k : Fin 4) (F : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 2) K :=
  aeval (fun v : Fin 8 ↦ if v = (antiPair k).1 then X 0 else if v = (antiPair k).2 then X 1 else 0) F

/-- Embed `MvPolynomial (Fin 2) K` into antipodal pair `k`. -/
private def embedAnti (k : Fin 4) (F : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 8) K :=
  rename (![(antiPair k).1, (antiPair k).2]) F

private theorem embedAnti_projAnti [Infinite K] (k : Fin 4) {F : MvPolynomial (Fin 8) K}
    (hF : F.vars ⊆ antiSlots k) : embedAnti k (projAnti k F) = F := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [embedAnti, eval_rename, projAnti]
  have h1 : eval (z ∘ ![(antiPair k).1, (antiPair k).2])
      (aeval (fun v : Fin 8 ↦ if v = (antiPair k).1 then (X 0 : MvPolynomial (Fin 2) K)
        else if v = (antiPair k).2 then X 1 else 0) F) =
      eval (fun v : Fin 8 ↦ if v = (antiPair k).1 then z (antiPair k).1
        else if v = (antiPair k).2 then z (antiPair k).2 else 0) F := by
    clear hF
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v ih =>
      simp only [map_mul, aeval_X, eval_X, ih]
      split_ifs <;> simp
  rw [h1]
  refine eval_congr_vars fun v hv ↦ ?_
  have hmem := hF hv; rw [antiSlots_eq_pair] at hmem
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · simp
  · simp [Ne.symm (antiPair_ne k)]

private theorem projAnti_ma2 (k : Fin 4) {F : MvPolynomial (Fin 8) K}
    (hMA : PolyMA F) (hF : F.vars ⊆ antiSlots k) :
    ∃ a11 a10 a01 a00 : K, projAnti k F = ma2 a11 a10 a01 a00 := by
  have hdeg : ∀ j : Fin 2, (projAnti k F).degreeOf j ≤ 1 := by
    have hdeg_le : ∀ (j : Fin 2) (G : MvPolynomial (Fin 8) K),
        (projAnti k G).degreeOf j ≤ G.degreeOf (![(antiPair k).1, (antiPair k).2] j) := by
      intro j G
      dsimp only [projAnti]
      conv_lhs => rw [G.as_sum, map_sum]
      refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun m hm ↦ ?_)
      simp only [projAnti, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      refine (degreeOf_C_mul_le _ j _).trans ((degreeOf_prod_le j _ _).trans ?_)
      have hne := antiPair_ne k
      calc ∑ v ∈ m.support, ((if v = (antiPair k).1 then (X 0 : MvPolynomial (Fin 2) K)
              else if v = (antiPair k).2 then X 1 else 0) ^ m v).degreeOf j
          ≤ ∑ v ∈ m.support, (if v = ![(antiPair k).1, (antiPair k).2] j then m v else 0) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            fin_cases j
            · simp only [Matrix.cons_val_zero]
              by_cases h1 : v = (antiPair k).1
              · subst h1; simp only [↓reduceIte]
                exact (degreeOf_pow_le 0 _ _).trans (by rw [degreeOf_X]; simp)
              · by_cases h2 : v = (antiPair k).2
                · subst h2; simp only [h1, ↓reduceIte]
                  exact (degreeOf_pow_le 0 _ _).trans (by rw [degreeOf_X]; simp)
                · simp only [h1, h2, ↓reduceIte]
                  by_cases hmv : m v = 0
                  · simp [hmv]
                  · simp [zero_pow hmv]
            · simp only [Matrix.cons_val_one, Matrix.head_cons]
              by_cases h1 : v = (antiPair k).1
              · subst h1; simp only [↓reduceIte, hne]
                exact (degreeOf_pow_le 1 _ _).trans (by rw [degreeOf_X]; simp)
              · by_cases h2 : v = (antiPair k).2
                · subst h2; simp only [h1, ↓reduceIte]
                  exact (degreeOf_pow_le 1 _ _).trans (by rw [degreeOf_X]; simp)
                · simp only [h1, h2, ↓reduceIte]
                  by_cases hmv : m v = 0
                  · simp [hmv]
                  · simp [zero_pow hmv]
        _ ≤ G.degreeOf (![(antiPair k).1, (antiPair k).2] j) := by
            rw [Finset.sum_ite_eq']
            split_ifs with hmem
            · exact degreeOf_eq_sup _ G ▸ Finset.le_sup (f := fun e : Fin 8 →₀ ℕ ↦ e _) hm
            · exact Nat.zero_le _
    intro j; exact (hdeg_le j F).trans (hMA _)
  let P2 := projAnti k F
  have hcoeff_XX : ∀ (a : K) (m : Fin 2 →₀ ℕ),
      (C a * X 0 * X 1 : MvPolynomial (Fin 2) K).coeff m =
        if m = Finsupp.single 0 1 + Finsupp.single 1 1 then a else 0 := fun a m ↦ by
    rw [mul_assoc, coeff_C_mul, X, X, monomial_mul_monomial, one_mul, coeff_monomial]
    by_cases h : Finsupp.single 0 1 + Finsupp.single 1 1 = m
    · rw [if_pos h, if_pos h.symm, mul_one]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  refine ⟨P2.coeff (Finsupp.single 0 1 + Finsupp.single 1 1),
    P2.coeff (Finsupp.single 0 1), P2.coeff (Finsupp.single 1 1), P2.coeff 0, ?_⟩
  ext m
  have h10_ne_0 : (Finsupp.single (0 : Fin 2) (1 : ℕ)) ≠ 0 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
  have h01_ne_0 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) ≠ 0 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
  have h11_ne_0 : (Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single 1 1) ≠ 0 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
  have h10_ne_01 : (Finsupp.single (0 : Fin 2) (1 : ℕ)) ≠ Finsupp.single 1 1 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
  have h11_ne_10 : (Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single 1 1) ≠ Finsupp.single 0 1 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
  have h11_ne_01 : (Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single 1 1) ≠ Finsupp.single 1 1 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
  by_cases hm : m ∈ P2.support
  · have h0 : m 0 ≤ 1 := (degreeOf_eq_sup 0 P2 ▸ Finset.le_sup (f := fun e : Fin 2 →₀ ℕ ↦ e 0) hm).trans (hdeg 0)
    have h1 : m 1 ≤ 1 := (degreeOf_eq_sup 1 P2 ▸ Finset.le_sup (f := fun e : Fin 2 →₀ ℕ ↦ e 1) hm).trans (hdeg 1)
    have hcases : m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨
        m = Finsupp.single 0 1 + Finsupp.single 1 1 := by
      interval_cases h0' : m 0 <;> interval_cases h1' : m 1
      · left; ext j; fin_cases j <;> simp [h0', h1']
      · right; right; left; ext j; fin_cases j <;> simp [h0', h1']
      · right; left; ext j; fin_cases j <;> simp [h0', h1']
      · right; right; right; ext j; fin_cases j <;> simp [h0', h1']
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp [P2, ma2, hcoeff_XX, coeff_X', coeff_C, h10_ne_0, h10_ne_0.symm, h01_ne_0, h01_ne_0.symm,
        h11_ne_0, h11_ne_0.symm, h10_ne_01, h10_ne_01.symm, h11_ne_10, h11_ne_10.symm,
        h11_ne_01, h11_ne_01.symm]
  · change P2.coeff m = _
    rw [notMem_support_iff.mp hm]
    simp only [ma2, MvPolynomial.coeff_add, hcoeff_XX, coeff_C_mul, coeff_X', coeff_C]
    have hm0 : P2.coeff m = 0 := notMem_support_iff.mp hm
    have hc3 : (if m = Finsupp.single 0 1 + Finsupp.single 1 1 then
        P2.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) else 0) = 0 := by
      split_ifs with h
      · rw [← h, hm0]
      · rfl
    have hc1 : P2.coeff (Finsupp.single 0 1) * (if Finsupp.single 0 1 = m then (1 : K) else 0) = 0 := by
      split_ifs with h
      · rw [h, hm0, zero_mul]
      · rw [mul_zero]
    have hc2 : P2.coeff (Finsupp.single 1 1) * (if Finsupp.single 1 1 = m then (1 : K) else 0) = 0 := by
      split_ifs with h
      · rw [h, hm0, zero_mul]
      · rw [mul_zero]
    have hc0 : (if (0 : Fin 2 →₀ ℕ) = m then P2.coeff 0 else 0) = 0 := by
      split_ifs with h
      · rw [h, hm0]
      · rfl
    rw [hc3, hc1, hc2, hc0]; ring

private theorem antiWX_WY_of_ma2 [CharZero K] (k : Fin 4) {A B : Fin 4 → MvPolynomial (Fin 8) K}
    {a11 a10 a01 a00 b11 b10 b01 b00 : K}
    (hA : A k = embedAnti k (ma2 a11 a10 a01 a00))
    (hB : B k = embedAnti k (ma2 b11 b10 b01 b00)) :
    (let wx := wronskY a11 a10 a01 a00 b11 b10 b01 b00
     let wy := wronskX a11 a10 a01 a00 b11 b10 b01 b00
     antiWX k A B = Polynomial.C wx.1 * Polynomial.X ^ 2 + Polynomial.C wx.2.1 * Polynomial.X + Polynomial.C wx.2.2 ∧
     antiWY k A B = Polynomial.C wy.1 * Polynomial.X ^ 2 + Polynomial.C wy.2.1 * Polynomial.X + Polynomial.C wy.2.2) := by
  have hne := antiPair_ne k
  have hA_eq : A k = C a11 * X (antiPair k).1 * X (antiPair k).2 + C a10 * X (antiPair k).1 +
      C a01 * X (antiPair k).2 + C a00 := by
    rw [hA]; simp [embedAnti, ma2]
  have hB_eq : B k = C b11 * X (antiPair k).1 * X (antiPair k).2 + C b10 * X (antiPair k).1 +
      C b01 * X (antiPair k).2 + C b00 := by
    rw [hB]; simp [embedAnti, ma2]
  have hMA : PolyMA (A k) ∧ PolyMA (B k) := by
    have hma : ∀ c11 c10 c01 c00 : K, PolyMA (C c11 * X (antiPair k).1 * X (antiPair k).2 +
        C c10 * X (antiPair k).1 + C c01 * X (antiPair k).2 + C c00 : MvPolynomial (Fin 8) K) := fun c11 c10 c01 c00 v ↦ by
      refine (degreeOf_add_le v _ _).trans (max_le ?_ (by simp))
      refine (degreeOf_add_le v _ _).trans (max_le ?_ ((degreeOf_C_mul_le _ v _).trans (by rw [degreeOf_X]; split_ifs <;> omega)))
      refine (degreeOf_add_le v _ _).trans (max_le ?_ ((degreeOf_C_mul_le _ v _).trans (by rw [degreeOf_X]; split_ifs <;> omega)))
      refine (degreeOf_mul_le v _ _).trans ?_
      have h1 : (C c11 * X (antiPair k).1 : MvPolynomial (Fin 8) K).degreeOf v ≤ (X (antiPair k).1 : MvPolynomial (Fin 8) K).degreeOf v :=
        degreeOf_C_mul_le _ v _
      rw [degreeOf_X] at h1; rw [degreeOf_X]
      split_ifs at h1 ⊢ with hvi hvj <;> first | exact absurd (hvi.symm.trans hvj) hne | omega
    rw [hA_eq, hB_eq]; exact ⟨hma _ _ _ _, hma _ _ _ _⟩
  have hv : (A k).vars ⊆ antiSlots k ∧ (B k).vars ⊆ antiSlots k := by
    have hvs : ∀ c11 c10 c01 c00 : K, (C c11 * X (antiPair k).1 * X (antiPair k).2 +
        C c10 * X (antiPair k).1 + C c01 * X (antiPair k).2 + C c00 : MvPolynomial (Fin 8) K).vars ⊆ antiSlots k := by
      intro c11 c10 c01 c00; rw [antiSlots_eq_pair]
      refine (vars_add_subset _ _).trans (union_subset ?_ (by simp))
      refine (vars_add_subset _ _).trans (union_subset ?_ ((vars_mul _ _).trans (union_subset (by simp) (by simp [vars_X]))))
      refine (vars_add_subset _ _).trans (union_subset ?_ ((vars_mul _ _).trans (union_subset (by simp) (by simp [vars_X]))))
      exact (vars_mul _ _).trans (union_subset ((vars_mul _ _).trans (union_subset (by simp) (by simp [vars_X]))) (by simp [vars_X]))
    rw [hA_eq, hB_eq]; exact ⟨hvs _ _ _ _, hvs _ _ _ _⟩
  constructor
  · apply evalX_injective (antiPair k).1
    rw [evalX_antiWX k hMA hv, hA_eq, hB_eq]
    have hpw : evalX (antiPair k).1 (Polynomial.X ^ 2 : Polynomial K) = X (antiPair k).1 ^ 2 := by
      simp [evalX]
    simp only [evalX_add, evalX_sub, evalX_mul, evalX_C, evalX_X, hpw, map_add, map_mul, map_sub,
      Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
      hne, hne.symm, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add, wronskY]
    ring
  · apply evalX_injective (antiPair k).2
    rw [evalX_antiWY k hMA hv, hA_eq, hB_eq]
    have hpw : evalX (antiPair k).2 (Polynomial.X ^ 2 : Polynomial K) = X (antiPair k).2 ^ 2 := by
      simp [evalX]
    simp only [evalX_add, evalX_sub, evalX_mul, evalX_C, evalX_X, hpw, map_add, map_mul, map_sub,
      Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
      hne, hne.symm, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add, wronskX]
    ring

private theorem facePull_anti_ma2 (k : Fin 4) (β : K × K × K × K) (a11 a10 a01 a00 : K) :
    facePull (antiSlots k) (fun _ ↦ β) (embedAnti k (ma2 a11 a10 a01 a00)) =
      embedAnti k (mobPull2 β a11 a10 a01 a00) := by
  classical
  let i := (antiPair k).1; let j := (antiPair k).2
  have hne : i ≠ j := antiPair_ne k
  have hslot : antiSlots k = {i, j} := antiSlots_eq_pair k
  let F := embedAnti k (ma2 a11 a10 a01 a00)
  have hF_eq : F = C a11 * X i * X j + C a10 * X i + C a01 * X j + C a00 := by
    simp [F, embedAnti, ma2, i, j]
  have hcoeff_XX : ∀ (a : K) (m : Fin 8 →₀ ℕ),
      (C a * X i * X j : MvPolynomial (Fin 8) K).coeff m =
        if m = Finsupp.single i 1 + Finsupp.single j 1 then a else 0 := fun a m ↦ by
    rw [mul_assoc, coeff_C_mul, X, X, monomial_mul_monomial, one_mul, coeff_monomial]
    by_cases h : Finsupp.single i 1 + Finsupp.single j 1 = m
    · rw [if_pos h, if_pos h.symm, mul_one]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  have hF_coeff : ∀ T : Finset (Fin 8), T ⊆ {i, j} →
      F.coeff (∑ v ∈ T, Finsupp.single v 1) =
        if T = {i, j} then a11 else if T = {i} then a10 else if T = {j} then a01 else a00 := by
    intro T hT
    have hcases : T = ∅ ∨ T = {i} ∨ T = {j} ∨ T = {i, j} := by
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
      · right; right; right; ext v; constructor
        · intro hv; exact hT hv
        · intro hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption
      · right; left; ext v; simp only [mem_singleton]; constructor
        · intro hv; have := hT hv; simp only [mem_insert, mem_singleton] at this
          exact this.resolve_right fun h ↦ hj (h ▸ hv)
        · rintro rfl; exact hi
      · right; right; left; ext v; simp only [mem_singleton]; constructor
        · intro hv; have := hT hv; simp only [mem_insert, mem_singleton] at this
          exact this.resolve_left fun h ↦ hi (h ▸ hv)
        · rintro rfl; exact hj
      · left; ext v; simp only [notMem_empty, iff_false]; intro hv
        have := hT hv; simp only [mem_insert, mem_singleton] at this
        exact this.elim (fun h ↦ hi (h ▸ hv)) (fun h ↦ hj (h ▸ hv))
    have hij_ne_i : ({i, j} : Finset (Fin 8)) ≠ {i} := fun h ↦ hne.symm (by
      have := congrArg (j ∈ ·) h; simp at this; exact this)
    have hij_ne_j : ({i, j} : Finset (Fin 8)) ≠ {j} := fun h ↦ hne (by
      have := congrArg (i ∈ ·) h; simp at this; exact this)
    have hi_ne_j : ({i} : Finset (Fin 8)) ≠ {j} := fun h ↦ hne (by
      have := congrArg (i ∈ ·) h; simp at this; exact this)
    have hsi_ne_0 : (Finsupp.single i (1 : ℕ)) ≠ 0 := by
      intro h; have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f i) h; simp at this
    have hsj_ne_0 : (Finsupp.single j (1 : ℕ)) ≠ 0 := by
      intro h; have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f j) h; simp at this
    have hsij_ne_0 : (Finsupp.single i (1 : ℕ) + Finsupp.single j 1) ≠ 0 := by
      intro h; have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f i) h; simp at this
    have hsi_ne_sj : (Finsupp.single i (1 : ℕ)) ≠ Finsupp.single j 1 := by
      intro h; have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f i) h; simp [hne] at this
    have hsij_ne_si : (Finsupp.single i (1 : ℕ) + Finsupp.single j 1) ≠ Finsupp.single i 1 := by
      intro h; have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f j) h; simp [hne.symm] at this
    have hsij_ne_sj : (Finsupp.single i (1 : ℕ) + Finsupp.single j 1) ≠ Finsupp.single j 1 := by
      intro h; have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f i) h; simp [hne] at this
    have hsum_ij : ∑ v ∈ ({i, j} : Finset (Fin 8)), Finsupp.single v (1 : ℕ) =
        Finsupp.single i 1 + Finsupp.single j 1 := by rw [Finset.sum_pair hne]
    rcases hcases with rfl | rfl | rfl | rfl
    · simp [hF_eq, hcoeff_XX, coeff_X', coeff_C, hsi_ne_0, hsi_ne_0.symm, hsj_ne_0, hsj_ne_0.symm,
        hsij_ne_0, hsij_ne_0.symm, (Finset.insert_ne_empty i {j}).symm,
        (Finset.singleton_ne_empty i).symm, (Finset.singleton_ne_empty j).symm]
    · simp [hF_eq, hcoeff_XX, coeff_X', coeff_C, hij_ne_i.symm, hsi_ne_0, hsi_ne_0.symm,
        hsi_ne_sj, hsi_ne_sj.symm, hsij_ne_si, hsij_ne_si.symm]
    · simp [hF_eq, hcoeff_XX, coeff_X', coeff_C, hij_ne_j.symm, hi_ne_j.symm, hsj_ne_0, hsj_ne_0.symm,
        hsi_ne_sj, hsi_ne_sj.symm, hsij_ne_sj, hsij_ne_sj.symm]
    · rw [hsum_ij]; simp [hF_eq, hcoeff_XX, coeff_X', coeff_C, hsi_ne_0, hsi_ne_0.symm,
        hsj_ne_0, hsj_ne_0.symm, hsij_ne_0, hsij_ne_0.symm, hsij_ne_si, hsij_ne_si.symm,
        hsij_ne_sj, hsij_ne_sj.symm]
  change facePull (antiSlots k) (fun _ ↦ β) F = embedAnti k (mobPull2 β a11 a10 a01 a00)
  rw [facePull, hslot]
  have hpow : ({i, j} : Finset (Fin 8)).powerset = {∅, {i}, {j}, {i, j}} := by
    ext T; simp only [Finset.mem_powerset, mem_insert, mem_singleton]
    constructor
    · intro hT; by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
      · right; right; right; ext v; exact ⟨fun hv ↦ hT hv, fun hv ↦ by simp at hv; rcases hv with rfl | rfl <;> assumption⟩
      · right; left; ext v; simp only [mem_singleton]
        refine ⟨fun hv ↦ ?_, by rintro rfl; exact hi⟩
        have hmem := hT hv; simp only [mem_insert, mem_singleton] at hmem
        exact hmem.resolve_right fun h ↦ hj (h ▸ hv)
      · right; right; left; ext v; simp only [mem_singleton]
        refine ⟨fun hv ↦ ?_, by rintro rfl; exact hj⟩
        have hmem := hT hv; simp only [mem_insert, mem_singleton] at hmem
        exact hmem.resolve_left fun h ↦ hi (h ▸ hv)
      · left; ext v; simp only [notMem_empty, iff_false]; intro hv
        have hmem := hT hv; simp only [mem_insert, mem_singleton] at hmem
        exact hmem.elim (fun h ↦ hi (h ▸ hv)) (fun h ↦ hj (h ▸ hv))
    · rintro (rfl | rfl | rfl | rfl) <;> simp [Finset.subset_iff]
  rw [hpow]
  have hne1 : (∅ : Finset (Fin 8)) ∉ ({({i} : Finset (Fin 8)), {j}, {i, j}} : Finset _) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨(Finset.singleton_ne_empty i).symm, (Finset.singleton_ne_empty j).symm,
      (Finset.insert_ne_empty i {j}).symm⟩
  have hne2 : ({i} : Finset (Fin 8)) ∉ ({({j} : Finset (Fin 8)), {i, j}} : Finset _) := by
    simp only [mem_insert, mem_singleton, not_or]; constructor
    · intro h; exact hne (by have := congrArg (i ∈ ·) h; simp at this; exact this)
    · intro h; exact hne.symm (by have := congrArg (j ∈ ·) h; simp at this; exact this)
  have hne3 : ({j} : Finset (Fin 8)) ∉ ({({i, j} : Finset (Fin 8))} : Finset _) := by
    simp only [mem_singleton]; intro h; exact hne (by have := congrArg (i ∈ ·) h; simp at this; exact this)
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton]
  have hsq : ∀ T : Finset (Fin 8), Multiaffine.squarefreeExponent T = ∑ v ∈ T, Finsupp.single v 1 := fun T ↦ by
    ext v; simp [Multiaffine.squarefreeExponent, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_boole]
  have hc0 := hF_coeff ∅ (by simp)
  have hci := hF_coeff {i} (by simp)
  have hcj := hF_coeff {j} (by simp)
  have hcij := hF_coeff {i, j} (by simp)
  have hne_ij_i : ({i, j} : Finset (Fin 8)) ≠ {i} := fun h ↦ hne.symm (by have := congrArg (j ∈ ·) h; simp at this; exact this)
  have hne_ij_j : ({i, j} : Finset (Fin 8)) ≠ {j} := fun h ↦ hne (by have := congrArg (i ∈ ·) h; simp at this; exact this)
  have hne_i_j : ({i} : Finset (Fin 8)) ≠ {j} := fun h ↦ hne (by have := congrArg (i ∈ ·) h; simp at this; exact this)
  simp only [hne_ij_i.symm, hne_ij_j.symm, hne_i_j.symm, ↓reduceIte,
    (Finset.singleton_ne_empty i).symm, (Finset.singleton_ne_empty j).symm,
    (Finset.insert_ne_empty i {j}).symm, Finset.insert_ne_empty] at hc0 hci hcj hcij
  rw [hsq ∅, hsq {i}, hsq {j}, hsq {i, j}, hc0, hci, hcj, hcij]
  have hs1 : ({i, j} : Finset (Fin 8)) \ ∅ = {i, j} := by simp
  have hs2 : ({i, j} : Finset (Fin 8)) \ {i} = {j} := by
    ext v; simp only [mem_sdiff, mem_insert, mem_singleton]
    by_cases hvi : v = i
    · subst hvi; simp [hne]
    · simp [hvi]
  have hs3 : ({i, j} : Finset (Fin 8)) \ {j} = {i} := by
    ext v; simp only [mem_sdiff, mem_insert, mem_singleton]
    by_cases hvj : v = j
    · subst hvj; simp [hne.symm]
    · simp [hvj]
  have hs4 : ({i, j} : Finset (Fin 8)) \ {i, j} = ∅ := by simp
  rw [hs1, hs2, hs3, hs4, Finset.prod_empty, Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_pair hne, Finset.prod_pair hne]
  simp only [embedAnti, mobPull2, ma2, map_add, map_mul, rename_C, rename_X, Matrix.cons_val, i, j]
  ring

/-- Standalone helper: `antiWY 0` of reversed pair `(revPoly A, revPoly B)` equals `antiWX 0 A B`. -/
private theorem antiWY_revPoly_zero [CharZero K] {A B : Fin 4 → MvPolynomial (Fin 8) K}
    (hAB : PolyMA (A 0) ∧ PolyMA (B 0))
    (hvars : (A 0).vars ⊆ antiSlots 0 ∧ (B 0).vars ⊆ antiSlots 0) :
    antiWY 0 (fun m ↦ revPoly (A m)) (fun m ↦ revPoly (B m)) = antiWX 0 A B := by
  have hrev_MA : PolyMA (revPoly (A 0)) ∧ PolyMA (revPoly (B 0)) :=
    ⟨polyMA_revPoly hAB.1, polyMA_revPoly hAB.2⟩
  have hrev_vars : (revPoly (A 0)).vars ⊆ antiSlots 0 ∧ (revPoly (B 0)).vars ⊆ antiSlots 0 := by
    have hslot_rev : ∀ v : Fin 8, v.rev ∈ antiSlots 0 → v ∈ antiSlots 0 := by decide
    exact ⟨fun v hv ↦ hslot_rev v (hvars.1 (mem_vars_revPoly.mp hv)),
      fun v hv ↦ hslot_rev v (hvars.2 (mem_vars_revPoly.mp hv))⟩
  apply evalX_injective 7
  have h1 : evalX 7 (antiWY 0 (fun m ↦ revPoly (A m)) (fun m ↦ revPoly (B m))) =
      pderiv 0 (revPoly (A 0)) * revPoly (B 0) - revPoly (A 0) * pderiv 0 (revPoly (B 0)) :=
    evalX_antiWY (A := fun m ↦ revPoly (A m)) (B := fun m ↦ revPoly (B m)) 0 hrev_MA hrev_vars
  have h2 : evalX 7 (antiWX 0 A B) =
      revPoly (pderiv 7 (A 0) * B 0 - A 0 * pderiv 7 (B 0)) := by
    rw [show (7 : Fin 8) = (0 : Fin 8).rev from rfl, ← revPoly_evalX]
    exact congrArg revPoly (evalX_antiWX (A := A) (B := B) 0 hAB hvars)
  rw [h1, h2]
  have hp1 : pderiv 0 (revPoly (A 0)) = revPoly (pderiv 7 (A 0)) := by
    rw [revPoly, revPoly, show (0 : Fin 8) = (7 : Fin 8).rev from rfl,
      rename_pderiv_of_injective Fin.rev_injective]
  have hp2 : pderiv 0 (revPoly (B 0)) = revPoly (pderiv 7 (B 0)) := by
    rw [revPoly, revPoly, show (0 : Fin 8) = (7 : Fin 8).rev from rfl,
      rename_pderiv_of_injective Fin.rev_injective]
  rw [hp1, hp2]; simp [revPoly]

set_option maxHeartbeats 2400000 in
/-- **Step 4 (`anti_uniform_normal`)**: every irreducible, full-support, multi-affine, GA rule
satisfying `AntipodalPairRankLE2 P` transforms under a single common Möbius pullback
`P' = cubePull P (fun _ ↦ β)` (`gdet β ≠ 0`) into either:
* **Case P (Parabolic)**: `P' = eval4Hom Q' (fun k ↦ C (c k) * X (antiPair k).1 + X (antiPair k).2) (fun _ ↦ 1)`
  with `∀ k, c k ≠ 0` AND `P' ∣ (∂_4 P' + ∂_5 P' + ∂_6 P' - C c0 * ∂_7 P')`; OR
* **Case H (Hyperbolic)**: `P' = eval4Hom Q' (antiCanHA s) (antiCanHB s)` for some `s : Fin 4 → Bool`,
  with `P' ∣ (X 4 ∂_4 P' + X 5 ∂_5 P' + X 6 ∂_6 P' - C c0 * X 7 ∂_7 P')` AND
  `P' ∣ (X 1 ∂_1 P' + X 2 ∂_2 P' + X 3 ∂_3 P' - C d0 * X 0 ∂_0 P')`. -/
theorem anti_uniform_normal [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hanti : AntipodalPairRankLE2 P) :
    ∃ (β : K × K × K × K) (Q' : MvPolynomial (Fin 4) K), gdet β ≠ 0 ∧ (∀ j, Q'.degreeOf j ≤ 1) ∧
      let P' := cubePull P (fun _ ↦ β)
      (∃ (c : Fin 4 → K) (c0 : K), (∀ k, c k ≠ 0) ∧
        P' = eval4Hom Q' (fun k ↦ C (c k) * X (antiPair k).1 + X (antiPair k).2) (fun _ ↦ 1) ∧
        P' ∣ (pderiv 4 P' + pderiv 5 P' + pderiv 6 P' - C c0 * pderiv 7 P')) ∨
      (∃ (s : Fin 4 → Bool) (c0 d0 : K),
        P' = eval4Hom Q' (antiCanHA s) (antiCanHB s) ∧
        P' ∣ (X 4 * pderiv 4 P' + X 5 * pderiv 5 P' + X 6 * pderiv 6 P' - C c0 * X 7 * pderiv 7 P') ∧
        P' ∣ (X 1 * pderiv 1 P' + X 2 * pderiv 2 P' + X 3 * pderiv 3 P' - C d0 * X 0 * pderiv 0 P')) := by
  classical
  have _ : Infinite K := IsAlgClosed.instInfinite
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨Q, A, B, hQ, hAB, hvarsAB, hP⟩ := hanti
  obtain ⟨-, -, -, halignX⟩ := anti_wronsk_full_align hirr hMA hvars hGA hAB hvarsAB hP
  obtain ⟨mu0, hmu0_ne, hmu0⟩ := halignX 0
  -- Extract slot-0 `ma2` coefficients and apply `wronsk_proportional_normal`!
  obtain ⟨a11, a10, a01, a00, hA0p⟩ := projAnti_ma2 0 (hAB 0).1 (hvarsAB 0).1
  obtain ⟨b11, b10, b01, b00, hB0p⟩ := projAnti_ma2 0 (hAB 0).2 (hvarsAB 0).2
  have hA0e : A 0 = embedAnti 0 (ma2 a11 a10 a01 a00) := by
    rw [← hA0p, embedAnti_projAnti 0 (hvarsAB 0).1]
  have hB0e : B 0 = embedAnti 0 (ma2 b11 b10 b01 b00) := by
    rw [← hB0p, embedAnti_projAnti 0 (hvarsAB 0).2]
  have hW0_ma := antiWX_WY_of_ma2 0 hA0e hB0e
  dsimp only at hW0_ma
  obtain ⟨hWX0_ne, hWY0_ne⟩ := anti_wX_wY_ne_zero hirr hMA hvars hAB hvarsAB hP 0
  have hWx_tuple_ne : wronskX a11 a10 a01 a00 b11 b10 b01 b00 ≠ (0, 0, 0) := fun h0 ↦ hWY0_ne (by
    rw [hW0_ma.2, h0]; simp)
  have hWy_tuple_ne : wronskY a11 a10 a01 a00 b11 b10 b01 b00 ≠ (0, 0, 0) := fun h0 ↦ hWX0_ne (by
    rw [hW0_ma.1, h0]; simp)
  have hprop_tuple : let wx := wronskX a11 a10 a01 a00 b11 b10 b01 b00
      let wy := wronskY a11 a10 a01 a00 b11 b10 b01 b00
      wx.1 = mu0⁻¹ * wy.1 ∧ wx.2.1 = mu0⁻¹ * wy.2.1 ∧ wx.2.2 = mu0⁻¹ * wy.2.2 := by
    have hinv : antiWY 0 A B = Polynomial.C mu0⁻¹ * antiWX 0 A B := by
      have h1 := congrArg (Polynomial.C mu0⁻¹ * ·) hmu0
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hmu0_ne, map_one, one_mul] at h1
      exact h1.symm
    rw [hW0_ma.1, hW0_ma.2] at hinv
    have hc2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hinv
    have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hinv
    have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) hinv
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at hc2 hc1 hc0
    exact ⟨hc2, hc1, hc0⟩
  obtain ⟨β, h0, hβ, hh0, hslot0_case⟩ := wronsk_proportional_normal h2
    a11 a10 a01 a00 b11 b10 b01 b00 mu0⁻¹ (inv_ne_zero hmu0_ne) hWx_tuple_ne hWy_tuple_ne hprop_tuple
  -- Apply `cubePull P (fun _ ↦ β)`!
  set P' := cubePull P (fun _ ↦ β)
  have hirr' : Irreducible P' := irreducible_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hβ)
  have hMA' : PolyMA P' := polyMA_cubePull P _
  have hvars' : P'.vars = Finset.univ := vars_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hβ)
  have hGA' : GenericAgree (evalP P') := genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA hβ
  -- Build the pulled-back `(A', B')` representation of `P'` directly from `antipodalPairRankLE2_cubePull`!
  let A' : Fin 4 → MvPolynomial (Fin 8) K := fun k ↦ facePull (antiSlots k) (fun _ ↦ β) (A k)
  let B' : Fin 4 → MvPolynomial (Fin 8) K := fun k ↦ facePull (antiSlots k) (fun _ ↦ β) (B k)
  have hAB' : ∀ k, PolyMA (A' k) ∧ PolyMA (B' k) := fun k ↦ ⟨polyMA_facePull _ _ _, polyMA_facePull _ _ _⟩
  have hvarsAB' : ∀ k, (A' k).vars ⊆ antiSlots k ∧ (B' k).vars ⊆ antiSlots k :=
    fun k ↦ ⟨vars_facePull_subset _ _ _, vars_facePull_subset _ _ _⟩
  have hP' : P' = eval4Hom Q A' B' := by
    -- Same calculation as `antipodalPairRankLE2_cubePull`!
    have hcp_sum : ∀ (s : Finset (Finset (Fin 4))) (f : Finset (Fin 4) → MvPolynomial (Fin 8) K),
        cubePull (∑ S ∈ s, f S) (fun _ ↦ β) = ∑ S ∈ s, cubePull (f S) (fun _ ↦ β) := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp [cubePull]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        simp only [cubePull, MvPolynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]
    dsimp only [P']; rw [hP, eval4Hom, hcp_sum, eval4Hom]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [mul_assoc, cubePull_C_mul, mul_assoc]; congr 1
    let G : Fin 4 → MvPolynomial (Fin 8) K := fun k ↦ if k ∈ S then A k else B k
    have hG_MA : ∀ k, PolyMA (G k) := fun k ↦ by simp only [G]; split_ifs; exact (hAB k).1; exact (hAB k).2
    have hG_vars : ∀ k, (G k).vars ⊆ antiSlots k := fun k ↦ by simp only [G]; split_ifs; exact (hvarsAB k).1; exact (hvarsAB k).2
    have hprod_eq : (∏ j ∈ S, A j) * (∏ j ∈ Sᶜ, B j) = ∏ k : Fin 4, G k := by
      rw [← Finset.prod_mul_prod_compl S G]; congr 1
      · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, hj]
      · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, Finset.mem_compl.mp hj]
    have hprod_fp : (∏ j ∈ S, A' j) * (∏ j ∈ Sᶜ, B' j) =
        ∏ k : Fin 4, facePull (antiSlots k) (fun _ ↦ β) (G k) := by
      rw [← Finset.prod_mul_prod_compl S (fun k ↦ facePull (antiSlots k) (fun _ ↦ β) (G k))]; congr 1
      · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, A', hj]
      · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, B', Finset.mem_compl.mp hj]
    rw [hprod_eq, hprod_fp, Fin.prod_univ_four, Fin.prod_univ_four]
    have h01 : PolyMA (G 0 * G 1) := polyMA_mul_of_disjoint (hG_MA 0) (hG_MA 1) (hG_vars 0) (hG_vars 1) (by decide)
    have h01_v : (G 0 * G 1).vars ⊆ antiSlots 0 ∪ antiSlots 1 := (vars_mul _ _).trans (union_subset_union (hG_vars 0) (hG_vars 1))
    have h23 : PolyMA (G 2 * G 3) := polyMA_mul_of_disjoint (hG_MA 2) (hG_MA 3) (hG_vars 2) (hG_vars 3) (by decide)
    have h23_v : (G 2 * G 3).vars ⊆ antiSlots 2 ∪ antiSlots 3 := (vars_mul _ _).trans (union_subset_union (hG_vars 2) (hG_vars 3))
    have hU : (antiSlots 0 ∪ antiSlots 1) ∪ (antiSlots 2 ∪ antiSlots 3) = Finset.univ := by decide
    have htop : cubePull ((G 0 * G 1) * (G 2 * G 3)) (fun _ ↦ β) =
        facePull (antiSlots 0 ∪ antiSlots 1) (fun _ ↦ β) (G 0 * G 1) *
        facePull (antiSlots 2 ∪ antiSlots 3) (fun _ ↦ β) (G 2 * G 3) := by
      rw [cubePull_mul_of_disjoint h01 h23 h01_v h23_v (by decide), hU, compl_univ, prod_empty, mul_one]
    have hassoc : G 0 * G 1 * G 2 * G 3 = (G 0 * G 1) * (G 2 * G 3) := by ring
    rw [hassoc, htop,
      facePull_mul_of_disjoint (hG_MA 0) (hG_MA 1) (hG_vars 0) (hG_vars 1) (by decide),
      facePull_mul_of_disjoint (hG_MA 2) (hG_MA 3) (hG_vars 2) (hG_vars 3) (by decide)]
    ring
  -- Compute `antiWY 0 A' B'` directly from `hslot0_case`!
  have hA'0_eq : A' 0 = embedAnti 0 (mobPull2 β a11 a10 a01 a00) := by
    dsimp only [A']; rw [hA0e]; exact facePull_anti_ma2 0 β a11 a10 a01 a00
  have hB'0_eq : B' 0 = embedAnti 0 (mobPull2 β b11 b10 b01 b00) := by
    dsimp only [B']; rw [hB0e]; exact facePull_anti_ma2 0 β b11 b10 b01 b00
  have hW_lin : ∀ (F G : MvPolynomial (Fin 8) K) (v : Fin 8),
      pderiv v (C h0.1 * F + C h0.2.1 * G) * (C h0.2.2.1 * F + C h0.2.2.2 * G) -
        (C h0.1 * F + C h0.2.1 * G) * pderiv v (C h0.2.2.1 * F + C h0.2.2.2 * G) =
        C (gdet h0) * (pderiv v F * G - F * pderiv v G) := fun F G v ↦ by
    simp only [gdet, map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C,
      mul_zero, zero_add]; ring
  -- Run full Wronskian alignment on `P'`!
  obtain ⟨c0', hV0', halignY', halignX'⟩ := anti_wronsk_full_align hirr' hMA' hvars' hGA' hAB' hvarsAB' hP'
  -- Dispatch the 3 branches of `hslot0_case`: Parabolic (`const`), Hyperbolic `+1`, Hyperbolic `-1`!
  rcases hslot0_case with ⟨hA0_p, hB0_p⟩ | ⟨-, hA0_p, hB0_p⟩ | ⟨-, hA0_p, hB0_p⟩
  · -- **CASE P (Parabolic)**: `antiWY 0 A' B'` is a nonzero constant!
    have hWY0'_C : antiWY 0 A' B' = Polynomial.C ((gdet h0)⁻¹ * mu0⁻¹) := by
      apply evalX_injective 7
      change evalX (antiPair 0).2 (antiWY 0 A' B') = _
      rw [evalX_antiWY 0 (hAB' 0) (hvarsAB' 0), evalX_C]
      have h1 := hW_lin (A' 0) (B' 0) 0
      have hA_emb : C h0.1 * A' 0 + C h0.2.1 * B' 0 = C mu0⁻¹ * X 0 + X 7 := by
        rw [hA'0_eq, hB'0_eq]
        have hlin : C h0.1 * embedAnti 0 (mobPull2 β a11 a10 a01 a00) +
            C h0.2.1 * embedAnti 0 (mobPull2 β b11 b10 b01 b00) =
            embedAnti 0 (C h0.1 * mobPull2 β a11 a10 a01 a00 + C h0.2.1 * mobPull2 β b11 b10 b01 b00) := by
          simp only [embedAnti, map_add, map_mul, rename_C]
        rw [hlin, hA0_p]; simp [embedAnti, antiPair]
      have hB_emb : C h0.2.2.1 * A' 0 + C h0.2.2.2 * B' 0 = 1 := by
        rw [hA'0_eq, hB'0_eq]
        have hlin : C h0.2.2.1 * embedAnti 0 (mobPull2 β a11 a10 a01 a00) +
            C h0.2.2.2 * embedAnti 0 (mobPull2 β b11 b10 b01 b00) =
            embedAnti 0 (C h0.2.2.1 * mobPull2 β a11 a10 a01 a00 + C h0.2.2.2 * mobPull2 β b11 b10 b01 b00) := by
          simp only [embedAnti, map_add, map_mul, rename_C]
        rw [hlin, hB0_p]; simp [embedAnti]
      rw [hA_emb, hB_emb] at h1
      simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, pderiv_one,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at h1
      have h2' := congrArg (C (gdet h0)⁻¹ * ·) h1.symm
      simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hh0, map_one, one_mul] at h2'
      simpa [antiPair] using h2'
    -- For every `k : Fin 4`, use `companion_pencil_parabolic` to normalize `(A' k, B' k)` to `(C (c k) * X i + X j, 1)`!
    have hslot_norm : ∀ k : Fin 4, ∃ (ck : K) (hk : K × K × K × K), ck ≠ 0 ∧ gdet hk ≠ 0 ∧
        A' k = C hk.1 * (C ck * X (antiPair k).1 + X (antiPair k).2) + C hk.2.1 * 1 ∧
        B' k = C hk.2.2.1 * (C ck * X (antiPair k).1 + X (antiPair k).2) + C hk.2.2.2 * 1 := by
      intro k
      obtain ⟨lamk, hlamk, hWYk⟩ := halignY' k
      obtain ⟨muk, hmuk, hWXk⟩ := halignX' k
      obtain ⟨x11, x10, x01, x00, hAp⟩ := projAnti_ma2 k (hAB' k).1 (hvarsAB' k).1
      obtain ⟨y11, y10, y01, y00, hBp⟩ := projAnti_ma2 k (hAB' k).2 (hvarsAB' k).2
      have hAe : A' k = embedAnti k (ma2 x11 x10 x01 x00) := by rw [← hAp, embedAnti_projAnti k (hvarsAB' k).1]
      have hBe : B' k = embedAnti k (ma2 y11 y10 y01 y00) := by rw [← hBp, embedAnti_projAnti k (hvarsAB' k).2]
      have hWk := antiWX_WY_of_ma2 k hAe hBe; dsimp only at hWk
      rw [hWY0'_C, ← map_mul] at hWYk hWXk
      have hWXk_eq : wronskY x11 x10 x01 x00 y11 y10 y01 y00 = (0, 0, muk * ((gdet h0)⁻¹ * mu0⁻¹)) := by
        rw [hWXk] at hWk
        have c2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hWk.1
        have c1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hWk.1
        have c0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) hWk.1
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add] at c2 c1 c0
        exact Prod.ext c2.symm (Prod.ext c1.symm c0.symm)
      have hWYk_eq : wronskX x11 x10 x01 x00 y11 y10 y01 y00 =
          (0, 0, (muk * ((gdet h0)⁻¹ * mu0⁻¹)) * (lamk * muk⁻¹)) := by
        rw [hWYk] at hWk
        have c2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hWk.2
        have c1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hWk.2
        have c0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) hWk.2
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add] at c2 c1 c0
        have hmul_eq : lamk * ((gdet h0)⁻¹ * mu0⁻¹) = muk * ((gdet h0)⁻¹ * mu0⁻¹) * (lamk * muk⁻¹) := by
          field_simp [hmuk]
        exact Prod.ext c2.symm (Prod.ext c1.symm (hmul_eq ▸ c0.symm))
      have hlam_base : muk * ((gdet h0)⁻¹ * mu0⁻¹) ≠ 0 :=
        mul_ne_zero hmuk (mul_ne_zero (inv_ne_zero hh0) (inv_ne_zero hmu0_ne))
      have hck_ne : lamk * muk⁻¹ ≠ 0 := mul_ne_zero hlamk (inv_ne_zero hmuk)
      obtain ⟨hk, hhk, hA2, hB2⟩ := companion_pencil_parabolic h2 hck_ne hlam_base hWYk_eq hWXk_eq
      refine ⟨lamk * muk⁻¹, hk, hck_ne, hhk, ?_, ?_⟩
      · rw [hAe, hA2]; simp [embedAnti, antiPair]
      · rw [hBe, hB2]; simp [embedAnti, antiPair]
    choose c h_mat hc_ne hh_ne hA_mat hB_mat using hslot_norm
    refine ⟨β, mobPull4 Q h_mat, hβ, mobPull4_deg_le_one Q h_mat, Or.inl ⟨c, c0', hc_ne, ?_, ?_⟩⟩
    · change P' = _
      rw [hP', eval4Hom_mobPull4 hQ]
      exact congrArg₂ (eval4Hom Q) (funext hA_mat) (funext hB_mat)
    · -- Cancel the nonzero constant `(gdet h0)⁻¹ * mu0⁻¹` from `hV0'`!
      have hκ : (gdet h0)⁻¹ * mu0⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hh0) (inv_ne_zero hmu0_ne)
      rw [hWY0'_C, ← map_mul, evalX_C, evalX_C, evalX_C, evalX_C] at hV0'
      obtain ⟨U, hU⟩ := hV0'
      refine ⟨C ((gdet h0)⁻¹ * mu0⁻¹)⁻¹ * U, ?_⟩
      have h1 := congrArg (C ((gdet h0)⁻¹ * mu0⁻¹)⁻¹ * ·) hU
      simp only [mul_sub, mul_add, ← mul_assoc, ← C_mul] at h1
      have hcancel : ((gdet h0)⁻¹ * mu0⁻¹)⁻¹ * (gdet h0)⁻¹ * mu0⁻¹ = 1 := by field_simp [hh0, hmu0_ne]
      have hcancel2 : ((gdet h0)⁻¹ * mu0⁻¹)⁻¹ * c0' * (gdet h0)⁻¹ * mu0⁻¹ = c0' := by field_simp [hh0, hmu0_ne]
      rw [hcancel, hcancel2, map_one, one_mul] at h1
      change pderiv 4 P' + pderiv 5 P' + pderiv 6 P' - C c0' * pderiv 7 P' = P' * (C ((gdet h0)⁻¹ * mu0⁻¹)⁻¹ * U)
      linear_combination h1
  · -- **CASE H (`+1`)** and **CASE H (`-1`)**: unify both hyperbolic branches!
    have hWY0'_X : antiWY 0 A' B' = Polynomial.C (gdet h0)⁻¹ * Polynomial.X := by
      apply evalX_injective 7
      change evalX (antiPair 0).2 (antiWY 0 A' B') = _
      rw [evalX_antiWY 0 (hAB' 0) (hvarsAB' 0), evalX_mul, evalX_C, evalX_X]
      have h1 := hW_lin (A' 0) (B' 0) 0
      have hA_emb : C h0.1 * A' 0 + C h0.2.1 * B' 0 = X 0 * X 7 := by
        rw [hA'0_eq, hB'0_eq]
        have hlin : C h0.1 * embedAnti 0 (mobPull2 β a11 a10 a01 a00) +
            C h0.2.1 * embedAnti 0 (mobPull2 β b11 b10 b01 b00) =
            embedAnti 0 (C h0.1 * mobPull2 β a11 a10 a01 a00 + C h0.2.1 * mobPull2 β b11 b10 b01 b00) := by
          simp only [embedAnti, map_add, map_mul, rename_C]
        rw [hlin, hA0_p]; simp [embedAnti, antiPair]
      have hB_emb : C h0.2.2.1 * A' 0 + C h0.2.2.2 * B' 0 = 1 := by
        rw [hA'0_eq, hB'0_eq]
        have hlin : C h0.2.2.1 * embedAnti 0 (mobPull2 β a11 a10 a01 a00) +
            C h0.2.2.2 * embedAnti 0 (mobPull2 β b11 b10 b01 b00) =
            embedAnti 0 (C h0.2.2.1 * mobPull2 β a11 a10 a01 a00 + C h0.2.2.2 * mobPull2 β b11 b10 b01 b00) := by
          simp only [embedAnti, map_add, map_mul, rename_C]
        rw [hlin, hB0_p]; simp [embedAnti]
      rw [hA_emb, hB_emb] at h1
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_X, pderiv_one,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at h1
      have h2' := congrArg (C (gdet h0)⁻¹ * ·) h1.symm
      simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hh0, map_one, one_mul] at h2'
      simpa [antiPair] using h2'
    -- For every `k : Fin 4`, `antiWX k` and `antiWY k` are multiples of `X`, and `disc(wx) = disc(wy)` forces `lamk = ±muk`!
    have hslot_norm : ∀ k : Fin 4, ∃ (sk : Bool) (hk : K × K × K × K), gdet hk ≠ 0 ∧
        A' k = C hk.1 * antiCanHA (fun _ ↦ sk) k + C hk.2.1 * antiCanHB (fun _ ↦ sk) k ∧
        B' k = C hk.2.2.1 * antiCanHA (fun _ ↦ sk) k + C hk.2.2.2 * antiCanHB (fun _ ↦ sk) k := by
      intro k
      obtain ⟨lamk, hlamk, hWYk⟩ := halignY' k
      obtain ⟨muk, hmuk, hWXk⟩ := halignX' k
      obtain ⟨x11, x10, x01, x00, hAp⟩ := projAnti_ma2 k (hAB' k).1 (hvarsAB' k).1
      obtain ⟨y11, y10, y01, y00, hBp⟩ := projAnti_ma2 k (hAB' k).2 (hvarsAB' k).2
      have hAe : A' k = embedAnti k (ma2 x11 x10 x01 x00) := by rw [← hAp, embedAnti_projAnti k (hvarsAB' k).1]
      have hBe : B' k = embedAnti k (ma2 y11 y10 y01 y00) := by rw [← hBp, embedAnti_projAnti k (hvarsAB' k).2]
      have hWk := antiWX_WY_of_ma2 k hAe hBe; dsimp only at hWk
      rw [hWY0'_X, ← mul_assoc, ← map_mul] at hWYk hWXk
      have hWXk_eq : wronskY x11 x10 x01 x00 y11 y10 y01 y00 = (0, muk * (gdet h0)⁻¹, 0) := by
        rw [hWXk] at hWk
        have c2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hWk.1
        have c1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hWk.1
        have c0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) hWk.1
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add] at c2 c1 c0
        exact Prod.ext c2.symm (Prod.ext c1.symm c0.symm)
      have hWYk_eq : wronskX x11 x10 x01 x00 y11 y10 y01 y00 = (0, lamk * (gdet h0)⁻¹, 0) := by
        rw [hWYk] at hWk
        have c2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hWk.2
        have c1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hWk.2
        have c0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) hWk.2
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add] at c2 c1 c0
        exact Prod.ext c2.symm (Prod.ext c1.symm c0.symm)
      -- Identity `disc(wronskX) = disc(wronskY)` gives `(lamk * (gdet h0)⁻¹)^2 = (muk * (gdet h0)⁻¹)^2`!
      have hdisc : (lamk * (gdet h0)⁻¹) ^ 2 = (muk * (gdet h0)⁻¹) ^ 2 := by
        have hx := hWYk_eq; have hy := hWXk_eq
        simp only [wronskX, wronskY, Prod.mk.injEq] at hx hy
        obtain ⟨hx2, hx1, hx0⟩ := hx; obtain ⟨hy2, hy1, hy0⟩ := hy
        have hid : (x11 * y00 + x10 * y01 - x01 * y10 - x00 * y11) ^ 2 -
            4 * (x11 * y01 - x01 * y11) * (x10 * y00 - x00 * y10) =
            (x11 * y00 + x01 * y10 - x10 * y01 - x00 * y11) ^ 2 -
            4 * (x11 * y10 - x10 * y11) * (x01 * y00 - x00 * y01) := by ring
        rw [hx1, hx2, hx0, hy1, hy2, hy0] at hid
        linear_combination hid
      have hpm : lamk * (gdet h0)⁻¹ = muk * (gdet h0)⁻¹ ∨ lamk * (gdet h0)⁻¹ = -(muk * (gdet h0)⁻¹) :=
        sq_eq_sq_iff_eq_or_eq_neg.mp hdisc
      have hmu_base : muk * (gdet h0)⁻¹ ≠ 0 := mul_ne_zero hmuk (inv_ne_zero hh0)
      rcases hpm with hpos | hneg
      · rw [hpos] at hWYk_eq
        obtain ⟨hk, hhk, hA2, hB2⟩ := companion_pencil_hyp_pos h2 hmu_base hWYk_eq hWXk_eq
        refine ⟨true, hk, hhk, ?_, ?_⟩
        · rw [hAe, hA2]; simp [embedAnti, antiCanHA, antiCanHB, antiPair]
        · rw [hBe, hB2]; simp [embedAnti, antiCanHA, antiCanHB, antiPair]
      · rw [hneg] at hWYk_eq
        obtain ⟨hk, hhk, hA2, hB2⟩ := companion_pencil_hyp_neg h2 hmu_base hWYk_eq hWXk_eq
        refine ⟨false, hk, hhk, ?_, ?_⟩
        · rw [hAe, hA2]; simp [embedAnti, antiCanHA, antiCanHB, antiPair]
        · rw [hBe, hB2]; simp [embedAnti, antiCanHA, antiCanHB, antiPair]
    choose s h_mat hh_ne hA_mat hB_mat using hslot_norm
    -- Also get `V_0^rev` by applying `anti_wronsk_align_y` to `revPoly P'`!
    have hrev_AB' : revPoly P' = eval4Hom Q (fun k ↦ revPoly (A' k)) (fun k ↦ revPoly (B' k)) := by
      rw [hP', revPoly, eval4Hom, eval4Hom, map_sum]
      refine Finset.sum_congr rfl fun S _ ↦ by simp [map_mul, rename_C, map_prod, revPoly]
    have hrev_MA' : ∀ m : Fin 4, PolyMA (revPoly (A' m)) ∧ PolyMA (revPoly (B' m)) :=
      fun m ↦ ⟨polyMA_revPoly (hAB' m).1, polyMA_revPoly (hAB' m).2⟩
    have hrev_vars' : ∀ m : Fin 4, (revPoly (A' m)).vars ⊆ antiSlots m ∧ (revPoly (B' m)).vars ⊆ antiSlots m := by
      have hslot_rev : ∀ (m : Fin 4) (v : Fin 8), v.rev ∈ antiSlots m → v ∈ antiSlots m := by decide
      intro m
      exact ⟨fun v hv ↦ hslot_rev m v ((hvarsAB' m).1 (mem_vars_revPoly.mp hv)),
        fun v hv ↦ hslot_rev m v ((hvarsAB' m).2 (mem_vars_revPoly.mp hv))⟩
    obtain ⟨d0', hV0_rev', -⟩ := anti_wronsk_align_y (irreducible_revPoly hirr') (polyMA_revPoly hMA')
      (vars_revPoly_eq_univ hvars') ((genericAgree_revPoly_iff hirr' hMA' hvars').mpr hGA')
      hrev_MA' hrev_vars' hrev_AB'
    have hrev_WY0 : antiWY 0 (fun m ↦ revPoly (A' m)) (fun m ↦ revPoly (B' m)) = antiWX 0 A' B' :=
      antiWY_revPoly_zero (hAB' 0) (hvarsAB' 0)
    obtain ⟨mu0', hmu0'_ne, hWX0'⟩ := halignX' 0
    refine ⟨β, mobPull4 Q h_mat, hβ, mobPull4_deg_le_one Q h_mat, Or.inr ⟨s, c0', d0', ?_, ?_, ?_⟩⟩
    · change P' = _
      rw [hP', eval4Hom_mobPull4 hQ]
      exact congrArg₂ (eval4Hom Q)
        (funext fun k ↦ by simpa [antiCanHA, antiCanHB] using hA_mat k)
        (funext fun k ↦ by simpa [antiCanHA, antiCanHB] using hB_mat k)
    · rw [hWY0'_X, ← mul_assoc, ← map_mul, evalX_mul, evalX_mul, evalX_mul, evalX_mul,
        evalX_C, evalX_C, evalX_C, evalX_C, evalX_X, evalX_X, evalX_X, evalX_X] at hV0'
      obtain ⟨U, hU⟩ := hV0'
      refine ⟨C (gdet h0) * U, ?_⟩
      have h1 := congrArg (C (gdet h0) * ·) hU
      simp only [mul_sub, mul_add, ← mul_assoc, ← C_mul] at h1
      have hc1 : gdet h0 * (gdet h0)⁻¹ = 1 := mul_inv_cancel₀ hh0
      have hc2 : gdet h0 * c0' * (gdet h0)⁻¹ = c0' := by field_simp [hh0]
      rw [hc1, hc2, map_one, one_mul] at h1
      change X 4 * pderiv 4 P' + X 5 * pderiv 5 P' + X 6 * pderiv 6 P' - C c0' * X 7 * pderiv 7 P' =
        P' * (C (gdet h0) * U)
      linear_combination h1
    · rw [hrev_WY0, hWX0', hWY0'_X, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        evalX_mul, evalX_mul, evalX_mul, evalX_mul,
        evalX_C, evalX_C, evalX_C, evalX_C, evalX_X, evalX_X, evalX_X, evalX_X] at hV0_rev'
      obtain ⟨U, hU⟩ := hV0_rev'
      have h1 := congrArg revPoly hU
      have hpd_rev : ∀ v : Fin 8, revPoly (pderiv v (revPoly P')) = pderiv v.rev P' := fun v ↦ by
        rw [revPoly, revPoly, rename_pderiv_of_injective Fin.rev_injective,
          show rename Fin.rev (rename Fin.rev P') = P' from revPoly_revPoly P']
      simp only [revPoly, map_sub, map_add, map_mul, rename_C, rename_X] at h1
      rw [show rename Fin.rev (rename Fin.rev P') = P' from revPoly_revPoly P'] at h1
      have hpr4 : rename Fin.rev (pderiv 4 (rename Fin.rev P')) = pderiv 3 P' := hpd_rev 4
      have hpr5 : rename Fin.rev (pderiv 5 (rename Fin.rev P')) = pderiv 2 P' := hpd_rev 5
      have hpr6 : rename Fin.rev (pderiv 6 (rename Fin.rev P')) = pderiv 1 P' := hpd_rev 6
      have hpr7 : rename Fin.rev (pderiv 7 (rename Fin.rev P')) = pderiv 0 P' := hpd_rev 7
      rw [hpr4, hpr5, hpr6, hpr7] at h1
      have hκ : mu0' * (gdet h0)⁻¹ ≠ 0 := mul_ne_zero hmu0'_ne (inv_ne_zero hh0)
      refine ⟨C (mu0' * (gdet h0)⁻¹)⁻¹ * rename Fin.rev U, ?_⟩
      have h2' := congrArg (C (mu0' * (gdet h0)⁻¹)⁻¹ * ·) h1
      simp only [mul_sub, mul_add, ← mul_assoc, ← C_mul] at h2'
      have hc1 : (mu0' * (gdet h0)⁻¹)⁻¹ * mu0' * (gdet h0)⁻¹ = 1 := by field_simp [hmu0'_ne, hh0]
      have hc2 : (mu0' * (gdet h0)⁻¹)⁻¹ * d0' * mu0' * (gdet h0)⁻¹ = d0' := by field_simp [hmu0'_ne, hh0]
      rw [hc1, hc2, map_one, one_mul] at h2'
      change X 1 * pderiv 1 P' + X 2 * pderiv 2 P' + X 3 * pderiv 3 P' - C d0' * X 0 * pderiv 0 P' =
        P' * (C (mu0' * (gdet h0)⁻¹)⁻¹ * rename Fin.rev U)
      have hr4 : (4 : Fin 8).rev = 3 := rfl
      have hr5 : (5 : Fin 8).rev = 2 := rfl
      have hr6 : (6 : Fin 8).rev = 1 := rfl
      have hr7 : (7 : Fin 8).rev = 0 := rfl
      rw [hr4, hr5, hr6, hr7] at h2'
      linear_combination h2'
  · -- **CASE H (`-1`)**: exact same as Case H (`+1`) with `antiWY 0 A' B' = C (gdet h0)⁻¹ * X`!
    have hWY0'_X : antiWY 0 A' B' = Polynomial.C (gdet h0)⁻¹ * Polynomial.X := by
      apply evalX_injective 7
      change evalX (antiPair 0).2 (antiWY 0 A' B') = _
      rw [evalX_antiWY 0 (hAB' 0) (hvarsAB' 0), evalX_mul, evalX_C, evalX_X]
      have h1 := hW_lin (A' 0) (B' 0) 0
      have hA_emb : C h0.1 * A' 0 + C h0.2.1 * B' 0 = X 0 := by
        rw [hA'0_eq, hB'0_eq]
        have hlin : C h0.1 * embedAnti 0 (mobPull2 β a11 a10 a01 a00) +
            C h0.2.1 * embedAnti 0 (mobPull2 β b11 b10 b01 b00) =
            embedAnti 0 (C h0.1 * mobPull2 β a11 a10 a01 a00 + C h0.2.1 * mobPull2 β b11 b10 b01 b00) := by
          simp only [embedAnti, map_add, map_mul, rename_C]
        rw [hlin, hA0_p]; simp [embedAnti, antiPair]
      have hB_emb : C h0.2.2.1 * A' 0 + C h0.2.2.2 * B' 0 = X 7 := by
        rw [hA'0_eq, hB'0_eq]
        have hlin : C h0.2.2.1 * embedAnti 0 (mobPull2 β a11 a10 a01 a00) +
            C h0.2.2.2 * embedAnti 0 (mobPull2 β b11 b10 b01 b00) =
            embedAnti 0 (C h0.2.2.1 * mobPull2 β a11 a10 a01 a00 + C h0.2.2.2 * mobPull2 β b11 b10 b01 b00) := by
          simp only [embedAnti, map_add, map_mul, rename_C]
        rw [hlin, hB0_p]; simp [embedAnti, antiPair]
      rw [hA_emb, hB_emb] at h1
      simp only [pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte, one_mul, mul_zero, sub_zero] at h1
      have h2' := congrArg (C (gdet h0)⁻¹ * ·) h1.symm
      simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hh0, map_one, one_mul] at h2'
      simpa [antiPair] using h2'
    have hslot_norm : ∀ k : Fin 4, ∃ (sk : Bool) (hk : K × K × K × K), gdet hk ≠ 0 ∧
        A' k = C hk.1 * antiCanHA (fun _ ↦ sk) k + C hk.2.1 * antiCanHB (fun _ ↦ sk) k ∧
        B' k = C hk.2.2.1 * antiCanHA (fun _ ↦ sk) k + C hk.2.2.2 * antiCanHB (fun _ ↦ sk) k := by
      intro k
      obtain ⟨lamk, hlamk, hWYk⟩ := halignY' k
      obtain ⟨muk, hmuk, hWXk⟩ := halignX' k
      obtain ⟨x11, x10, x01, x00, hAp⟩ := projAnti_ma2 k (hAB' k).1 (hvarsAB' k).1
      obtain ⟨y11, y10, y01, y00, hBp⟩ := projAnti_ma2 k (hAB' k).2 (hvarsAB' k).2
      have hAe : A' k = embedAnti k (ma2 x11 x10 x01 x00) := by rw [← hAp, embedAnti_projAnti k (hvarsAB' k).1]
      have hBe : B' k = embedAnti k (ma2 y11 y10 y01 y00) := by rw [← hBp, embedAnti_projAnti k (hvarsAB' k).2]
      have hWk := antiWX_WY_of_ma2 k hAe hBe; dsimp only at hWk
      rw [hWY0'_X, ← mul_assoc, ← map_mul] at hWYk hWXk
      have hWXk_eq : wronskY x11 x10 x01 x00 y11 y10 y01 y00 = (0, muk * (gdet h0)⁻¹, 0) := by
        rw [hWXk] at hWk
        have c2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hWk.1
        have c1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hWk.1
        have c0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) hWk.1
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add] at c2 c1 c0
        exact Prod.ext c2.symm (Prod.ext c1.symm c0.symm)
      have hWYk_eq : wronskX x11 x10 x01 x00 y11 y10 y01 y00 = (0, lamk * (gdet h0)⁻¹, 0) := by
        rw [hWYk] at hWk
        have c2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hWk.2
        have c1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hWk.2
        have c0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) hWk.2
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add] at c2 c1 c0
        exact Prod.ext c2.symm (Prod.ext c1.symm c0.symm)
      have hdisc : (lamk * (gdet h0)⁻¹) ^ 2 = (muk * (gdet h0)⁻¹) ^ 2 := by
        have hx := hWYk_eq; have hy := hWXk_eq
        simp only [wronskX, wronskY, Prod.mk.injEq] at hx hy
        obtain ⟨hx2, hx1, hx0⟩ := hx; obtain ⟨hy2, hy1, hy0⟩ := hy
        have hid : (x11 * y00 + x10 * y01 - x01 * y10 - x00 * y11) ^ 2 -
            4 * (x11 * y01 - x01 * y11) * (x10 * y00 - x00 * y10) =
            (x11 * y00 + x01 * y10 - x10 * y01 - x00 * y11) ^ 2 -
            4 * (x11 * y10 - x10 * y11) * (x01 * y00 - x00 * y01) := by ring
        rw [hx1, hx2, hx0, hy1, hy2, hy0] at hid
        linear_combination hid
      have hpm : lamk * (gdet h0)⁻¹ = muk * (gdet h0)⁻¹ ∨ lamk * (gdet h0)⁻¹ = -(muk * (gdet h0)⁻¹) :=
        sq_eq_sq_iff_eq_or_eq_neg.mp hdisc
      have hmu_base : muk * (gdet h0)⁻¹ ≠ 0 := mul_ne_zero hmuk (inv_ne_zero hh0)
      rcases hpm with hpos | hneg
      · rw [hpos] at hWYk_eq
        obtain ⟨hk, hhk, hA2, hB2⟩ := companion_pencil_hyp_pos h2 hmu_base hWYk_eq hWXk_eq
        refine ⟨true, hk, hhk, ?_, ?_⟩
        · rw [hAe, hA2]; simp [embedAnti, antiCanHA, antiCanHB, antiPair]
        · rw [hBe, hB2]; simp [embedAnti, antiCanHA, antiCanHB, antiPair]
      · rw [hneg] at hWYk_eq
        obtain ⟨hk, hhk, hA2, hB2⟩ := companion_pencil_hyp_neg h2 hmu_base hWYk_eq hWXk_eq
        refine ⟨false, hk, hhk, ?_, ?_⟩
        · rw [hAe, hA2]; simp [embedAnti, antiCanHA, antiCanHB, antiPair]
        · rw [hBe, hB2]; simp [embedAnti, antiCanHA, antiCanHB, antiPair]
    choose s h_mat hh_ne hA_mat hB_mat using hslot_norm
    have hrev_AB' : revPoly P' = eval4Hom Q (fun k ↦ revPoly (A' k)) (fun k ↦ revPoly (B' k)) := by
      rw [hP', revPoly, eval4Hom, eval4Hom, map_sum]
      refine Finset.sum_congr rfl fun S _ ↦ by simp [map_mul, rename_C, map_prod, revPoly]
    have hrev_MA' : ∀ m : Fin 4, PolyMA (revPoly (A' m)) ∧ PolyMA (revPoly (B' m)) :=
      fun m ↦ ⟨polyMA_revPoly (hAB' m).1, polyMA_revPoly (hAB' m).2⟩
    have hrev_vars' : ∀ m : Fin 4, (revPoly (A' m)).vars ⊆ antiSlots m ∧ (revPoly (B' m)).vars ⊆ antiSlots m := by
      have hslot_rev : ∀ (m : Fin 4) (v : Fin 8), v.rev ∈ antiSlots m → v ∈ antiSlots m := by decide
      intro m
      exact ⟨fun v hv ↦ hslot_rev m v ((hvarsAB' m).1 (mem_vars_revPoly.mp hv)),
        fun v hv ↦ hslot_rev m v ((hvarsAB' m).2 (mem_vars_revPoly.mp hv))⟩
    obtain ⟨d0', hV0_rev', -⟩ := anti_wronsk_align_y (irreducible_revPoly hirr') (polyMA_revPoly hMA')
      (vars_revPoly_eq_univ hvars') ((genericAgree_revPoly_iff hirr' hMA' hvars').mpr hGA')
      hrev_MA' hrev_vars' hrev_AB'
    have hrev_WY0 : antiWY 0 (fun m ↦ revPoly (A' m)) (fun m ↦ revPoly (B' m)) = antiWX 0 A' B' :=
      antiWY_revPoly_zero (hAB' 0) (hvarsAB' 0)
    obtain ⟨mu0', hmu0'_ne, hWX0'⟩ := halignX' 0
    refine ⟨β, mobPull4 Q h_mat, hβ, mobPull4_deg_le_one Q h_mat, Or.inr ⟨s, c0', d0', ?_, ?_, ?_⟩⟩
    · change P' = _
      rw [hP', eval4Hom_mobPull4 hQ]
      exact congrArg₂ (eval4Hom Q)
        (funext fun k ↦ by simpa [antiCanHA, antiCanHB] using hA_mat k)
        (funext fun k ↦ by simpa [antiCanHA, antiCanHB] using hB_mat k)
    · rw [hWY0'_X, ← mul_assoc, ← map_mul, evalX_mul, evalX_mul, evalX_mul, evalX_mul,
        evalX_C, evalX_C, evalX_C, evalX_C, evalX_X, evalX_X, evalX_X, evalX_X] at hV0'
      obtain ⟨U, hU⟩ := hV0'
      refine ⟨C (gdet h0) * U, ?_⟩
      have h1 := congrArg (C (gdet h0) * ·) hU
      simp only [mul_sub, mul_add, ← mul_assoc, ← C_mul] at h1
      have hc1 : gdet h0 * (gdet h0)⁻¹ = 1 := mul_inv_cancel₀ hh0
      have hc2 : gdet h0 * c0' * (gdet h0)⁻¹ = c0' := by field_simp [hh0]
      rw [hc1, hc2, map_one, one_mul] at h1
      change X 4 * pderiv 4 P' + X 5 * pderiv 5 P' + X 6 * pderiv 6 P' - C c0' * X 7 * pderiv 7 P' =
        P' * (C (gdet h0) * U)
      linear_combination h1
    · rw [hrev_WY0, hWX0', hWY0'_X, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        evalX_mul, evalX_mul, evalX_mul, evalX_mul,
        evalX_C, evalX_C, evalX_C, evalX_C, evalX_X, evalX_X, evalX_X, evalX_X] at hV0_rev'
      obtain ⟨U, hU⟩ := hV0_rev'
      have h1 := congrArg revPoly hU
      have hpd_rev : ∀ v : Fin 8, revPoly (pderiv v (revPoly P')) = pderiv v.rev P' := fun v ↦ by
        rw [revPoly, revPoly, rename_pderiv_of_injective Fin.rev_injective,
          show rename Fin.rev (rename Fin.rev P') = P' from revPoly_revPoly P']
      simp only [revPoly, map_sub, map_add, map_mul, rename_C, rename_X] at h1
      rw [show rename Fin.rev (rename Fin.rev P') = P' from revPoly_revPoly P'] at h1
      have hpr4 : rename Fin.rev (pderiv 4 (rename Fin.rev P')) = pderiv 3 P' := hpd_rev 4
      have hpr5 : rename Fin.rev (pderiv 5 (rename Fin.rev P')) = pderiv 2 P' := hpd_rev 5
      have hpr6 : rename Fin.rev (pderiv 6 (rename Fin.rev P')) = pderiv 1 P' := hpd_rev 6
      have hpr7 : rename Fin.rev (pderiv 7 (rename Fin.rev P')) = pderiv 0 P' := hpd_rev 7
      rw [hpr4, hpr5, hpr6, hpr7] at h1
      have hκ : mu0' * (gdet h0)⁻¹ ≠ 0 := mul_ne_zero hmu0'_ne (inv_ne_zero hh0)
      refine ⟨C (mu0' * (gdet h0)⁻¹)⁻¹ * rename Fin.rev U, ?_⟩
      have h2' := congrArg (C (mu0' * (gdet h0)⁻¹)⁻¹ * ·) h1
      simp only [mul_sub, mul_add, ← mul_assoc, ← C_mul] at h2'
      have hc1 : (mu0' * (gdet h0)⁻¹)⁻¹ * mu0' * (gdet h0)⁻¹ = 1 := by field_simp [hmu0'_ne, hh0]
      have hc2 : (mu0' * (gdet h0)⁻¹)⁻¹ * d0' * mu0' * (gdet h0)⁻¹ = d0' := by field_simp [hmu0'_ne, hh0]
      rw [hc1, hc2, map_one, one_mul] at h2'
      change X 1 * pderiv 1 P' + X 2 * pderiv 2 P' + X 3 * pderiv 3 P' - C d0' * X 0 * pderiv 0 P' =
        P' * (C (mu0' * (gdet h0)⁻¹)⁻¹ * rename Fin.rev U)
      have hr4 : (4 : Fin 8).rev = 3 := rfl
      have hr5 : (5 : Fin 8).rev = 2 := rfl
      have hr6 : (6 : Fin 8).rev = 1 := rfl
      have hr7 : (7 : Fin 8).rev = 0 := rfl
      rw [hr4, hr5, hr6, hr7] at h2'
      linear_combination h2'

end

end IntegrableSystems.CubeType.O2DirectPhase2

