module

public import IntegrableSystems.Classification.CubeTypeConjEBlowup
public import IntegrableSystems.Classification.CubeTypeConjEJacobian

/-!
# Conjecture E, Lemma C_S: several singular lower cubes

Lemma C_S and its corollary "independent free pairs" of `docs/conjectures/o2-conjecture-E.md`
(Round 2, §R2), generalizing `crossRep_lineCoeff_eq_zero` and `crossRep_eq_zero_of_minor`
(one replaced pair) to a set `S` of lower cubes.

* `crossRep_mul_pairs`: scaling the four lower pairs by `c ℓ` multiplies `crossRep` by the
  pair weights of the two upper cubes.
* `selNb`, `selDb`: the four lower pairs with the pairs of the cubes in `S` replaced by
  `(n ℓ, d ℓ)` and the true pairs `(−B_ℓ(z), A_ℓ(z))` of the other cubes; so
  `crossRep Q z (selNb Q S z n) (selDb Q S z d) i j` is the note's `C^{(S)}_{ij}(z; (n_ℓ, d_ℓ))`.
* `foB Q z v ℓ = dB_ℓ(v)`, `foA Q z v ℓ = dA_ℓ(v)`: the differentials at `z` in direction `v`
  (first Taylor coefficients along `z + εv`); the note's first-order pair is
  `p_ℓ(v) = (−foB, foA)`.
* `crossRep_firstOrder_eq_zero` (**Lemma C_S**): if all crosses vanish and every cube of `S` is
  singular at `z` (`A_ℓ(z) = B_ℓ(z) = 0`), then for every direction `v` the cross with the pairs
  of the cubes in `S` replaced by their first-order pairs `p_ℓ(v)` vanishes.
* `FirstOrderRank Q S z`: the map `v ↦ ([p_ℓ(v)])_{ℓ∈S} ∈ (ℙ¹)^S` has rank `|S|` at some
  point: there are `ζ₀` and directions `ξ_m` (`m ∈ S`) with
  `det (det(p_ℓ(ζ₀), p_ℓ(ξ_m)))_{m,ℓ ∈ S} ≠ 0`. In the chart `dA_ℓ(ζ₀) ≠ 0` the entry
  `det(p_ℓ(ζ₀), p_ℓ(ξ_m))` is `−dA_ℓ(ζ₀)²` times the derivative of the ratio `−dB_ℓ/dA_ℓ` at `ζ₀`
  in direction `ξ_m`, so this is the note's condition `r = |S|` (rank of
  `ζ ↦ (−dB_ℓ(ζ)/dA_ℓ(ζ))_{ℓ∈S}` at a generic `ζ`), written without a chart.
* `crossRep_eq_zero_of_firstOrderRank` (**Corollary, independent free pairs**): over a field of
  characteristic zero, under `FirstOrderRank` the cross `C^{(S)}_{ij}(z; ·)` vanishes for all
  `|S|` free pairs `(n_ℓ, d_ℓ) ∈ K²`.

Relation to the note. The note states Lemma C_S for multiaffine cross-vanishing `P`; here only
`CrossVanish Q` is assumed (multi-affinity is not needed for the identity). The corollary is
stated with the rank at one point (equivalently at a generic point); the note's dimension count
for `(K^×)^S · Λ` is replaced by the Jacobian criterion `eq_zero_of_aeval_eq_zero` applied to
`(c, ζ) ↦ (c_ℓ p_ℓ(ζ))_{ℓ∈S}`. Characteristic zero is used there (the note works over an
algebraically closed field of characteristic zero). For `S = {ℓ}`, `FirstOrderRank` holds as
soon as `dA_ℓ, dB_ℓ` are independent, which is the hypothesis of `crossRep_eq_zero_of_minor`.

Scope: Lemma C_S and its corollary. Not Lemma D_S, not Conjecture E, not O2 or BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.ConjE

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Scaling several pairs -/

section Scale

variable {A : Type*} [CommRing A] [Algebra K A] {Q : (Fin 8 → K) → K}

/-- The pair weights of upper face `i` when the pair of cube `ℓ` is scaled by `c ℓ`. -/
def pairWs (c : Fin 4 → A) (i : Fin 4) : Fin 8 → A :=
  ![1, 1, 1, 1, c (upperLow i 0), c (upperLow i 1), c (upperLow i 2), 1]

theorem prod_pairWs_ne_zero [IsDomain A] {c : Fin 4 → A} (hc : ∀ ℓ, c ℓ ≠ 0) (i : Fin 4) :
    ∏ k, pairWs c i k ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  fin_cases k <;> simp [pairWs, hc]

omit [Algebra K A] in
private theorem upN_mul (z : Fin 11 → A) (nb c : Fin 4 → A) (x : A) (i : Fin 4) :
    upN z (fun ℓ ↦ c ℓ * nb ℓ) x i = fun k ↦ pairWs c i k * upN z nb x i k := by
  ext k
  fin_cases k <;> simp [upN, pairWs]

omit [Algebra K A] in
private theorem upD_mul (db c : Fin 4 → A) (x : A) (i : Fin 4) :
    upD (fun ℓ ↦ c ℓ * db ℓ) x i = fun k ↦ pairWs c i k * upD db x i k := by
  ext k
  fin_cases k <;> simp [upD, pairWs]

/-- **Pair homogeneity, several pairs**: scaling the pair of every cube `ℓ` by `c ℓ`
multiplies `crossRep` by the weights of the two upper faces. -/
theorem crossRep_mul_pairs (z : Fin 11 → A) (nb db c : Fin 4 → A) (i j : Fin 4) :
    crossRep Q z (fun ℓ ↦ c ℓ * nb ℓ) (fun ℓ ↦ c ℓ * db ℓ) i j =
      (∏ k, pairWs c i k) * (∏ k, pairWs c j k) * crossRep Q z nb db i j := by
  simp only [crossRep, upB, upA, upN_mul, upD_mul, homog_mul]
  ring

end Scale

/-! ## Lemma C_S -/

section LemmaCS

variable (Q : (Fin 8 → K) → K)

/-- Lower numerators with the cubes of `S` replaced by `n`. -/
noncomputable def selNb (S : Finset (Fin 4)) (z : Fin 11 → K) (n : Fin 4 → K) : Fin 4 → K :=
  fun ℓ ↦ if ℓ ∈ S then n ℓ else -eval z (lowerB Q ℓ)

/-- Lower denominators with the cubes of `S` replaced by `d`. -/
noncomputable def selDb (S : Finset (Fin 4)) (z : Fin 11 → K) (d : Fin 4 → K) : Fin 4 → K :=
  fun ℓ ↦ if ℓ ∈ S then d ℓ else eval z (lowerA Q ℓ)

/-- The differential `dB_ℓ(v)` of `B_ℓ` at `z`. -/
noncomputable def foB (z v : Fin 11 → K) (ℓ : Fin 4) : K := lineCoeff z v (lowerB Q ℓ)

/-- The differential `dA_ℓ(v)` of `A_ℓ` at `z`. -/
noncomputable def foA (z v : Fin 11 → K) (ℓ : Fin 4) : K := lineCoeff z v (lowerA Q ℓ)

variable {Q}

/-- **Lemma C_S** (`o2-conjecture-E.md` R2): if every cross polynomial of `Q` vanishes and every
lower cube `ℓ ∈ S` of `z` lies in the singular locus, then for every direction `v` the cross
with the pairs of the cubes in `S` replaced by their first-order pairs
`p_ℓ(v) = (−dB_ℓ(v), dA_ℓ(v))` (and the true pairs of the other cubes) vanishes. -/
theorem crossRep_firstOrder_eq_zero (hCV : CrossVanish Q) {S : Finset (Fin 4)} {z : Fin 11 → K}
    (hsing : ∀ ℓ ∈ S, eval z (lowerB Q ℓ) = 0 ∧ eval z (lowerA Q ℓ) = 0) (v : Fin 11 → K)
    (i j : Fin 4) :
    crossRep Q z (selNb Q S z fun ℓ ↦ -foB Q z v ℓ) (selDb Q S z fun ℓ ↦ foA Q z v ℓ) i j = 0 := by
  classical
  set φ := aeval (R := K) (linePt z v) with hφ
  set nb : Fin 4 → Polynomial K := fun m ↦ -φ (lowerB Q m) with hnb
  set db : Fin 4 → Polynomial K := fun m ↦ φ (lowerA Q m) with hdb
  have h1 : crossRep Q (linePt z v) nb db i j = 0 := by
    have := aeval_crossPoly (Q := Q) φ i j
    rw [hCV i j, map_zero] at this
    simpa only [hφ, aeval_X] using this.symm
  set c : Fin 4 → Polynomial K := fun m ↦ if m ∈ S then Polynomial.X else 1 with hc
  set nb' : Fin 4 → Polynomial K := fun m ↦ if m ∈ S then (nb m).divX else nb m with hnb'
  set db' : Fin 4 → Polynomial K := fun m ↦ if m ∈ S then (db m).divX else db m with hdb'
  have hsplit : ∀ p : Polynomial K, p.coeff 0 = 0 → p = Polynomial.X * p.divX := by
    intro p hp
    conv_lhs => rw [← Polynomial.divX_mul_X_add p]
    rw [hp, map_zero, add_zero, mul_comm]
  have hn : nb = fun m ↦ c m * nb' m := by
    funext m
    by_cases hm : m ∈ S
    · simp only [hc, hnb', hm, ite_true]
      refine hsplit _ ?_
      rw [hnb]
      simp only [Polynomial.coeff_neg, hφ, coeff_zero_aeval_linePt, (hsing m hm).1, neg_zero]
    · simp [hc, hnb', hm]
  have hd : db = fun m ↦ c m * db' m := by
    funext m
    by_cases hm : m ∈ S
    · simp only [hc, hdb', hm, ite_true]
      refine hsplit _ ?_
      rw [hdb]
      simp only [hφ, coeff_zero_aeval_linePt, (hsing m hm).2]
    · simp [hc, hdb', hm]
  have hc0 : ∀ m, c m ≠ 0 := fun m ↦ by
    by_cases hm : m ∈ S <;> simp [hc, hm, Polynomial.X_ne_zero]
  have h2 : crossRep Q (linePt z v) nb' db' i j = 0 := by
    have e := crossRep_mul_pairs (Q := Q) (linePt z v) nb' db' c i j
    rw [← hn, ← hd, h1] at e
    exact (mul_eq_zero.mp e.symm).resolve_left
      (mul_ne_zero (prod_pairWs_ne_zero hc0 i) (prod_pairWs_ne_zero hc0 j))
  have h3 := congrArg (Polynomial.aeval (0 : K)) h2
  rw [map_crossRep, map_zero] at h3
  convert h3 using 2
  · funext k; simp [linePt]
  · funext m
    by_cases hm : m ∈ S
    · simp only [selNb, hm, ite_true, hnb', Polynomial.coe_aeval_eq_eval,
        ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, hnb, Polynomial.coeff_neg,
        foB, lineCoeff, hφ]
    · simp only [selNb, hm, ite_false, hnb', Polynomial.coe_aeval_eq_eval, hnb,
        Polynomial.eval_neg, hφ, eval_zero_aeval_linePt]
  · funext m
    by_cases hm : m ∈ S
    · simp only [selDb, hm, ite_true, hdb', Polynomial.coe_aeval_eq_eval,
        ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, hdb, foA, lineCoeff, hφ]
    · simp only [selDb, hm, ite_false, hdb', Polynomial.coe_aeval_eq_eval, hdb, hφ,
        eval_zero_aeval_linePt]

end LemmaCS

/-! ## Independent free pairs -/

section Rank

/-- **First-order rank `|S|`**: there are a point `ζ₀` and directions `ξ_m` (`m ∈ S`) with
`det (det(p_ℓ(ζ₀), p_ℓ(ξ_m)))_{m,ℓ ∈ S} ≠ 0`, where `p_ℓ(v) = (−dB_ℓ(v), dA_ℓ(v))`. This is the
rank `|S|` of the differential at `ζ₀` of `v ↦ ([p_ℓ(v)])_{ℓ∈S} ∈ (ℙ¹)^S`. -/
def FirstOrderRank (Q : (Fin 8 → K) → K) (S : Finset (Fin 4)) (z : Fin 11 → K) : Prop :=
  ∃ (ζ₀ : Fin 11 → K) (ξ : Fin 4 → Fin 11 → K),
    (Matrix.of fun m ℓ : S ↦ -foB Q z ζ₀ ℓ * foA Q z (ξ m) ℓ -
      foA Q z ζ₀ ℓ * -foB Q z (ξ m) ℓ).det ≠ 0

variable {Q : (Fin 8 → K) → K}

/-- **Corollary of Lemma C_S (independent free pairs)** (`o2-conjecture-E.md` R2): over a
field of characteristic zero, if all crosses vanish, every cube of `S` is singular at `z`, and
the first-order map has rank `|S|`, then `C^{(S)}_{ij}(z; (n_ℓ, d_ℓ)_{ℓ∈S}) = 0` for all free
pairs `(n_ℓ, d_ℓ) ∈ K²`. -/
theorem crossRep_eq_zero_of_firstOrderRank [CharZero K] (hCV : CrossVanish Q)
    {S : Finset (Fin 4)} {z : Fin 11 → K}
    (hsing : ∀ ℓ ∈ S, eval z (lowerB Q ℓ) = 0 ∧ eval z (lowerA Q ℓ) = 0)
    (hrank : FirstOrderRank Q S z) (n d : Fin 4 → K) (i j : Fin 4) :
    crossRep Q z (selNb Q S z n) (selDb Q S z d) i j = 0 := by
  classical
  obtain ⟨ζ₀, ξ, hdet⟩ := hrank
  set β : Fin 4 → Fin 11 → K := fun ℓ k ↦ eval z (pderiv k (lowerB Q ℓ)) with hβ
  set α : Fin 4 → Fin 11 → K := fun ℓ k ↦ eval z (pderiv k (lowerA Q ℓ)) with hα
  have hfoB : ∀ v ℓ, foB Q z v ℓ = ∑ k, β ℓ k * v k := fun v ℓ ↦ by
    rw [foB, lineCoeff_eq_sum_pderiv]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hfoA : ∀ v ℓ, foA Q z v ℓ = ∑ k, α ℓ k * v k := fun v ℓ ↦ by
    rw [foA, lineCoeff_eq_sum_pderiv]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  -- The linear forms `dB_ℓ`, `dA_ℓ` in the variables `ζ = (X (inr k))`.
  set lB : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 11) K :=
    fun ℓ ↦ ∑ k, C (β ℓ k) * X (Sum.inr k) with hlB
  set lA : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 11) K :=
    fun ℓ ↦ ∑ k, C (α ℓ k) * X (Sum.inr k) with hlA
  have hevB : ∀ x ℓ, eval x (lB ℓ) = foB Q z (fun k ↦ x (Sum.inr k)) ℓ := fun x ℓ ↦ by
    simp [hlB, hfoB]
  have hevA : ∀ x ℓ, eval x (lA ℓ) = foA Q z (fun k ↦ x (Sum.inr k)) ℓ := fun x ℓ ↦ by
    simp [hlA, hfoA]
  set P : Fin 4 → Fin 2 → MvPolynomial (Fin 4 ⊕ Fin 11) K := fun ℓ ↦ ![-lB ℓ, lA ℓ] with hP
  -- The scaled first-order map `(c, ζ) ↦ (c_ℓ p_ℓ(ζ))_{ℓ ∈ S}`.
  set φ : S × Fin 2 → MvPolynomial (Fin 4 ⊕ Fin 11) K :=
    fun a ↦ X (Sum.inl (a.1 : Fin 4)) * P a.1 a.2 with hφ
  -- The cross as a polynomial in the free pairs.
  set F : MvPolynomial (S × Fin 2) K := crossRep Q (fun k ↦ C (z k))
      (fun ℓ ↦ if h : ℓ ∈ S then X (⟨ℓ, h⟩, 0) else C (-eval z (lowerB Q ℓ)))
      (fun ℓ ↦ if h : ℓ ∈ S then X (⟨ℓ, h⟩, 1) else C (eval z (lowerA Q ℓ))) i j with hF
  have hFev : ∀ e : S × Fin 2 → K, eval e F = crossRep Q z
      (fun ℓ ↦ if h : ℓ ∈ S then e (⟨ℓ, h⟩, 0) else -eval z (lowerB Q ℓ))
      (fun ℓ ↦ if h : ℓ ∈ S then e (⟨ℓ, h⟩, 1) else eval z (lowerA Q ℓ)) i j := by
    intro e
    have := map_crossRep (Q := Q) (aeval e : MvPolynomial (S × Fin 2) K →ₐ[K] K)
      (fun k ↦ C (z k)) (fun ℓ ↦ if h : ℓ ∈ S then X (⟨ℓ, h⟩, 0) else C (-eval z (lowerB Q ℓ)))
      (fun ℓ ↦ if h : ℓ ∈ S then X (⟨ℓ, h⟩, 1) else C (eval z (lowerA Q ℓ))) i j
    change aeval e F = _
    rw [hF, this]
    congr 1
    · funext k; simp
    · funext ℓ; split_ifs <;> simp
    · funext ℓ; split_ifs <;> simp
  -- Step 1: the cross vanishes on the image of the scaled first-order map.
  have hcomp : aeval φ F = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero, eval_aeval_eq, hFev]
    set v : Fin 11 → K := fun k ↦ x (Sum.inr k)
    set c : Fin 4 → K := fun ℓ ↦ if ℓ ∈ S then x (Sum.inl ℓ) else 1
    have e := crossRep_mul_pairs (Q := Q) z (selNb Q S z fun ℓ ↦ -foB Q z v ℓ)
      (selDb Q S z fun ℓ ↦ foA Q z v ℓ) c i j
    rw [crossRep_firstOrder_eq_zero hCV hsing v i j, mul_zero] at e
    rw [← e]
    congr 1
    · funext ℓ
      by_cases hℓ : ℓ ∈ S
      · simp [hℓ, selNb, c, hφ, hP, hevB, v]
      · simp [hℓ, selNb, c]
    · funext ℓ
      by_cases hℓ : ℓ ∈ S
      · simp [hℓ, selDb, c, hφ, hP, hevA, v]
      · simp [hℓ, selDb, c]
  -- Step 2: the Jacobian of the scaled first-order map has trivial left kernel.
  set Dξ : Fin 4 → Derivation K (MvPolynomial (Fin 4 ⊕ Fin 11) K)
      (MvPolynomial (Fin 4 ⊕ Fin 11) K) :=
    fun m ↦ mkDerivation K (Sum.elim (fun _ ↦ 0) fun k ↦ C (ξ m k)) with hDξ
  set D : S × Fin 2 → Derivation K (MvPolynomial (Fin 4 ⊕ Fin 11) K)
      (MvPolynomial (Fin 4 ⊕ Fin 11) K) :=
    fun b ↦ ![pderiv (Sum.inl (b.1 : Fin 4)), Dξ b.1] b.2 with hD
  have hlB0 : ∀ m ℓ, pderiv (Sum.inl m) (lB ℓ) = 0 := fun m ℓ ↦ by
    simp [hlB, Derivation.leibniz]
  have hlA0 : ∀ m ℓ, pderiv (Sum.inl m) (lA ℓ) = 0 := fun m ℓ ↦ by
    simp [hlA, Derivation.leibniz]
  have hlB1 : ∀ m ℓ, Dξ m (lB ℓ) = C (foB Q z (ξ m) ℓ) := fun m ℓ ↦ by
    simp [hlB, hDξ, Derivation.leibniz, mkDerivation_X, hfoB, mul_comm]
  have hlA1 : ∀ m ℓ, Dξ m (lA ℓ) = C (foA Q z (ξ m) ℓ) := fun m ℓ ↦ by
    simp [hlA, hDξ, Derivation.leibniz, mkDerivation_X, hfoA, mul_comm]
  have hD0 : ∀ (m ℓ : S) (t : Fin 2), D (m, 0) (φ (ℓ, t)) = if ℓ = m then P ℓ t else 0 := by
    intro m ℓ t
    simp only [hD, hφ, Matrix.cons_val_zero, Derivation.leibniz, smul_eq_mul]
    have hPt : pderiv (Sum.inl (m : Fin 4)) (P ℓ t) = 0 := by
      fin_cases t <;> simp [hP, hlB0, hlA0]
    rw [hPt, mul_zero, zero_add]
    by_cases h : ℓ = m
    · subst h; simp
    · have : Sum.inl (ℓ : Fin 4) ≠ (Sum.inl (m : Fin 4) : Fin 4 ⊕ Fin 11) := fun e ↦
        h (Subtype.ext (Sum.inl_injective e))
      simp [pderiv_X_of_ne this, h]
  have hD1 : ∀ (m ℓ : S) (t : Fin 2), D (m, 1) (φ (ℓ, t)) =
      X (Sum.inl (ℓ : Fin 4)) * C (![-foB Q z (ξ m) ℓ, foA Q z (ξ m) ℓ] t) := by
    intro m ℓ t
    simp only [hD, hφ, Matrix.cons_val_one, Matrix.cons_val_zero, Derivation.leibniz,
      smul_eq_mul]
    have hX : Dξ m (X (Sum.inl (ℓ : Fin 4))) = 0 := by simp [hDξ, mkDerivation_X]
    rw [hX, mul_zero, add_zero]
    fin_cases t
    · simp [hP, hlB1]
    · simp [hP, hlA1]
  have hker : ∀ u : S × Fin 2 → MvPolynomial (Fin 4 ⊕ Fin 11) K,
      (∀ b, ∑ a, u a * D b (φ a) = 0) → u = 0 := by
    intro u hu
    set u' : S → Fin 2 → MvPolynomial (Fin 4 ⊕ Fin 11) K :=
      fun ℓ t ↦ X (Sum.inl (ℓ : Fin 4)) * u (ℓ, t) with hu'
    have hE : ∀ ℓ : S, u' ℓ 0 * P ℓ 0 + u' ℓ 1 * P ℓ 1 = 0 := by
      intro ℓ
      have h := hu (ℓ, 0)
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hD0, mul_ite, mul_zero] at h
      rw [Finset.sum_eq_single ℓ (fun b _ hb ↦ by simp [hb]) (by simp)] at h
      simp only [ite_true] at h
      simp only [hu']
      linear_combination X (Sum.inl (ℓ : Fin 4)) * h
    have hFm : ∀ m : S, ∑ ℓ : S, (u' ℓ 0 * C (-foB Q z (ξ m) ℓ) +
        u' ℓ 1 * C (foA Q z (ξ m) ℓ)) = 0 := by
      intro m
      have h := hu (m, 1)
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hD1] at h
      rw [← h]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [hu', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    set Np : Matrix S S (MvPolynomial (Fin 4 ⊕ Fin 11) K) := Matrix.of fun m ℓ ↦
      P ℓ 0 * C (foA Q z (ξ m) ℓ) - P ℓ 1 * C (-foB Q z (ξ m) ℓ) with hNp
    have hNdet : Np.det ≠ 0 := by
      intro h0
      apply hdet
      have e := congrArg (MvPolynomial.eval (Sum.elim (fun _ ↦ (1 : K)) ζ₀)) h0
      rw [RingHom.map_det, map_zero] at e
      rw [← e]
      congr 1
      ext m ℓ
      simp [hNp, hP, hevB, hevA]
    have hP0 : ∀ ℓ : S, P ℓ 0 ≠ 0 ∨ P ℓ 1 ≠ 0 := by
      intro ℓ
      by_contra hc
      push Not at hc
      exact hNdet (Matrix.det_eq_zero_of_column_eq_zero ℓ fun m ↦ by simp [hNp, hc.1, hc.2])
    have hsμ : ∀ ℓ : S, ∃ s μ : MvPolynomial (Fin 4 ⊕ Fin 11) K, s ≠ 0 ∧
        s * u' ℓ 0 = -P ℓ 1 * μ ∧ s * u' ℓ 1 = P ℓ 0 * μ := by
      intro ℓ
      rcases hP0 ℓ with h | h
      · exact ⟨P ℓ 0, u' ℓ 1, h, by linear_combination hE ℓ, by ring⟩
      · exact ⟨P ℓ 1, -u' ℓ 0, h, by ring, by linear_combination hE ℓ⟩
    choose s μ hs hs0 hs1 using hsμ
    set ν : S → MvPolynomial (Fin 4 ⊕ Fin 11) K :=
      fun ℓ ↦ (∏ ℓ' ∈ Finset.univ.erase ℓ, s ℓ') * μ ℓ with hν
    have hNν : Np.mulVec ν = 0 := by
      funext m
      have hterm : ∀ ℓ, Np m ℓ * ν ℓ = (∏ ℓ', s ℓ') *
          (u' ℓ 0 * C (-foB Q z (ξ m) ℓ) + u' ℓ 1 * C (foA Q z (ξ m) ℓ)) := by
        intro ℓ
        rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ ℓ)]
        simp only [hNp, hν, Matrix.of_apply]
        linear_combination -(∏ ℓ' ∈ Finset.univ.erase ℓ, s ℓ') *
          (C (-foB Q z (ξ m) ℓ) * hs0 ℓ + C (foA Q z (ξ m) ℓ) * hs1 ℓ)
      simp only [Matrix.mulVec, dotProduct, hterm, ← Finset.mul_sum, hFm m, mul_zero,
        Pi.zero_apply]
    have hν0 := Matrix.eq_zero_of_mulVec_eq_zero hNdet hNν
    have hμ : ∀ ℓ, μ ℓ = 0 := fun ℓ ↦ by
      have := congrFun hν0 ℓ
      simp only [hν, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun ℓ' _ ↦ hs ℓ')
    funext ⟨ℓ, t⟩
    have hX : X (Sum.inl (ℓ : Fin 4)) ≠ (0 : MvPolynomial (Fin 4 ⊕ Fin 11) K) := X_ne_zero _
    have hu'0 : u' ℓ t = 0 := by
      fin_cases t
      · have := hs0 ℓ
        rw [hμ, mul_zero] at this
        exact (mul_eq_zero.mp this).resolve_left (hs ℓ)
      · have := hs1 ℓ
        rw [hμ, mul_zero] at this
        exact (mul_eq_zero.mp this).resolve_left (hs ℓ)
    simp only [hu'] at hu'0
    exact (mul_eq_zero.mp hu'0).resolve_left hX
  -- Step 3: the Jacobian criterion.
  have hF0 : F = 0 := eq_zero_of_aeval_eq_zero φ D hker hcomp
  have := hFev fun a ↦ ![n a.1, d a.1] a.2
  rw [hF0, map_zero] at this
  rw [this]
  congr 1

end Rank

end IntegrableSystems.CubeType.ConjE
