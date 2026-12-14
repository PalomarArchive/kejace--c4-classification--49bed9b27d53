module

public import IntegrableSystems.Classification.CubeTypeConjELemmaB
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Inductions

/-!
# Conjecture E, Lemma C: the blow-up lemma, first-Taylor-coefficient form

Lemma C of `docs/conjectures/o2-conjecture-E.md` (§3.1) in the form singled out in §8 item 5:
when the lower cube `ℓ` of the initial data `z` lies in the singular locus `Σ = {A = B = 0}`,
the cross identities stay true after the pair `(−B_ℓ, A_ℓ)` of cube `ℓ` is replaced by its
first Taylor coefficient along any line, and hence (when `dA, dB` are independent at the point)
by any pair `(n, d) ∈ K²`. No curve selection is used.

* `rawIdx`, `upN`, `upD`, `upB`, `upA`, `crossRep`: the cleared upper forms and the cross
  `C_ij` with the four lower pairs `(nb ℓ, db ℓ)` given explicitly (values in any `K`-algebra).
  `crossRep Q z nb db i j` with `nb ℓ = −B_ℓ(z)`, `db ℓ = A_ℓ(z)` is `C_ij(z)`
  (`aeval_crossPoly`, `eval_crossPoly_eq_crossRep`); replacing one pair gives the paper's
  `C^{(ℓ)}_{ij}(z; n, d)`.
* `crossRep_pair_mul`: scaling the pair of cube `ℓ` by `t` scales `crossRep` by a product of
  `t`'s (the number of the two upper cubes `i, j` that contain `ℓ`).
* `lineCoeff z v p`: the coefficient of `ε` in `p(z + ε v)`; `lineCoeff_eq_sum_pderiv`:
  it is `∑ₖ vₖ ∂ₖp(z)`.
* `crossRep_lineCoeff_eq_zero` (**Lemma C, line form**): if all crosses vanish (`CrossVanish`)
  and `A_ℓ(z) = B_ℓ(z) = 0`, then for every direction `v ∈ K¹¹`,
  `C^{(ℓ)}_{ij}(z; −∂_v B_ℓ, ∂_v A_ℓ) = 0`.
* `crossRep_eq_zero_of_minor` (**Lemma C**): if moreover some `2 × 2` minor of the Jacobian of
  `(B_ℓ, A_ℓ)` at `z` is nonzero (`dA, dB` independent), then `C^{(ℓ)}_{ij}(z; n, d) = 0` for
  all `(n, d) ∈ K²`.

Relation to the note: the note assumes `P` irreducible, CV and depending on `X₇`, and uses curve
selection on `{P = 0}` to reach every `(n, d)`. Here only `CrossVanish Q` is assumed (no
multi-affinity, irreducibility or field hypothesis beyond `Field K`), and the independence of
`dA, dB` at the point replaces the curve selection, as proposed in §8 item 5. The line `z + εv`
may move all eleven coordinates, not only the seven of cube `ℓ`.

Scope: Lemma C only. Nothing here is a classification, O2 or BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.ConjE

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Crosses with explicit lower pairs -/

section Rep

variable {A : Type*} [CommRing A] [Algebra K A] (Q : (Fin 8 → K) → K)

/-- The four raw coordinates of upper face `i` (slots `0 … 3`). -/
def rawIdx : Fin 4 → Fin 4 → Fin 11 :=
  ![![1, 5, 6, 7], ![2, 5, 8, 9], ![3, 6, 8, 10], ![4, 7, 9, 10]]

/-- Numerators of upper face `i` with lower numerators `nb` and last entry `c`. -/
def upN (z : Fin 11 → A) (nb : Fin 4 → A) (c : A) (i : Fin 4) : Fin 8 → A :=
  ![z (rawIdx i 0), z (rawIdx i 1), z (rawIdx i 2), z (rawIdx i 3), nb (upperLow i 0),
    nb (upperLow i 1), nb (upperLow i 2), c]

/-- Denominators of upper face `i` with lower denominators `db` and last entry `c`. -/
def upD (db : Fin 4 → A) (c : A) (i : Fin 4) : Fin 8 → A :=
  ![1, 1, 1, 1, db (upperLow i 0), db (upperLow i 1), db (upperLow i 2), c]

/-- Cleared upper constant term with explicit lower pairs. -/
def upB (z : Fin 11 → A) (nb db : Fin 4 → A) (i : Fin 4) : A :=
  homog Q (upN z nb 0 i) (upD db 1 i)

/-- Cleared upper slope with explicit lower pairs. -/
def upA (z : Fin 11 → A) (nb db : Fin 4 → A) (i : Fin 4) : A :=
  homog Q (upN z nb 1 i) (upD db 0 i)

/-- **The cross with explicit lower pairs** `UB_i UA_j − UB_j UA_i`. With
`nb = −B(z)`, `db = A(z)` it is `C_ij(z)`; with one pair replaced by `(n, d)` it is the
blown-up cross `C^{(ℓ)}_{ij}(z; n, d)` of the note. -/
def crossRep (z : Fin 11 → A) (nb db : Fin 4 → A) (i j : Fin 4) : A :=
  upB Q z nb db i * upA Q z nb db j - upB Q z nb db j * upA Q z nb db i

variable {Q}

/-- `K`-algebra maps commute with the homogenization. -/
theorem map_homog {B : Type*} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (n d : Fin 8 → A) :
    φ (homog Q n d) = homog Q (fun j ↦ φ (n j)) (fun j ↦ φ (d j)) := by
  simp only [homog, map_sum, map_mul, map_prod, map_sub, AlgHom.commutes]

/-- **Naturality** of `crossRep` under `K`-algebra maps. -/
theorem map_crossRep {B : Type*} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (z : Fin 11 → A)
    (nb db : Fin 4 → A) (i j : Fin 4) :
    φ (crossRep Q z nb db i j) =
      crossRep Q (fun k ↦ φ (z k)) (fun ℓ ↦ φ (nb ℓ)) (fun ℓ ↦ φ (db ℓ)) i j := by
  have hN : ∀ c, (fun k ↦ φ (upN z nb c i k)) = upN (fun k ↦ φ (z k)) (fun ℓ ↦ φ (nb ℓ)) (φ c) i :=
    fun c ↦ by ext k; fin_cases k <;> simp [upN]
  have hN' : ∀ c, (fun k ↦ φ (upN z nb c j k)) = upN (fun k ↦ φ (z k)) (fun ℓ ↦ φ (nb ℓ)) (φ c) j :=
    fun c ↦ by ext k; fin_cases k <;> simp [upN]
  have hD : ∀ c, (fun k ↦ φ (upD db c i k)) = upD (fun ℓ ↦ φ (db ℓ)) (φ c) i :=
    fun c ↦ by ext k; fin_cases k <;> simp [upD]
  have hD' : ∀ c, (fun k ↦ φ (upD db c j k)) = upD (fun ℓ ↦ φ (db ℓ)) (φ c) j :=
    fun c ↦ by ext k; fin_cases k <;> simp [upD]
  simp only [crossRep, upB, upA, map_sub, map_mul, map_homog, hN, hN', hD, hD', map_zero, map_one]

/-- **Bridge**: a `K`-algebra map `φ` from the coordinate ring sends `C_ij` to the cross with
the lower pairs `(−φ B_ℓ, φ A_ℓ)` at the point `φ ∘ X`. -/
theorem aeval_crossPoly (φ : MvPolynomial (Fin 11) K →ₐ[K] A) (i j : Fin 4) :
    φ (crossPoly Q i j) = crossRep Q (fun k ↦ φ (X k)) (fun ℓ ↦ -φ (lowerB Q ℓ))
      (fun ℓ ↦ φ (lowerA Q ℓ)) i j := by
  have hU : ∀ (x y : MvPolynomial (Fin 11) K) (i : Fin 4),
      φ (homog Q (upperN Q x i) (upperD Q y i)) =
        homog Q (upN (fun k ↦ φ (X k)) (fun ℓ ↦ -φ (lowerB Q ℓ)) (φ x) i)
          (upD (fun ℓ ↦ φ (lowerA Q ℓ)) (φ y) i) := by
    intro x y i
    rw [map_homog]
    congr 1 <;> fin_cases i <;> ext k <;> fin_cases k <;>
      simp [upperN, upperD, upN, upD, rawIdx, upperLow]
  simp only [crossPoly, upperB, upperA, crossRep, upB, upA, map_sub, map_mul, hU, map_zero,
    map_one]

/-- **Bridge at a point**: `C_ij(z) = crossRep Q z (−B(z)) (A(z)) i j`. -/
theorem eval_crossPoly_eq_crossRep (z : Fin 11 → K) (i j : Fin 4) :
    eval z (crossPoly Q i j) = crossRep Q z (fun ℓ ↦ -eval z (lowerB Q ℓ))
      (fun ℓ ↦ eval z (lowerA Q ℓ)) i j := by
  have := aeval_crossPoly (Q := Q) (aeval z) i j
  simp only [aeval_X] at this
  exact this

/-- The pair weights of upper face `i` when the pair of cube `ℓ` is scaled by `t`. -/
def pairW (ℓ : Fin 4) (t : A) (i : Fin 4) : Fin 8 → A :=
  ![1, 1, 1, 1, if upperLow i 0 = ℓ then t else 1, if upperLow i 1 = ℓ then t else 1,
    if upperLow i 2 = ℓ then t else 1, 1]

theorem prod_pairW_ne_zero [IsDomain A] {t : A} (ht : t ≠ 0) (ℓ i : Fin 4) :
    ∏ k, pairW ℓ t i k ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  fin_cases k <;> simp only [pairW] <;> (try split_ifs) <;> simp [ht]

private theorem upN_pair (z : Fin 11 → A) (nb : Fin 4 → A) (ℓ : Fin 4) (t n c : A) (i : Fin 4) :
    upN z (update nb ℓ (t * n)) c i = fun k ↦ pairW ℓ t i k * upN z (update nb ℓ n) c i k := by
  ext k
  fin_cases k <;> simp only [upN, pairW] <;> (try simp only [update_apply]) <;>
    (try split_ifs) <;> simp_all

private theorem upD_pair (db : Fin 4 → A) (ℓ : Fin 4) (t d c : A) (i : Fin 4) :
    upD (update db ℓ (t * d)) c i = fun k ↦ pairW ℓ t i k * upD (update db ℓ d) c i k := by
  ext k
  fin_cases k <;> simp only [upD, pairW] <;> (try simp only [update_apply]) <;>
    (try split_ifs) <;> simp_all

/-- **Pair homogeneity**: scaling the pair of cube `ℓ` by `t` multiplies `crossRep` by the
weights of the two upper faces. -/
theorem crossRep_pair_mul (z : Fin 11 → A) (nb db : Fin 4 → A) (ℓ : Fin 4) (t n d : A)
    (i j : Fin 4) :
    crossRep Q z (update nb ℓ (t * n)) (update db ℓ (t * d)) i j =
      (∏ k, pairW ℓ t i k) * (∏ k, pairW ℓ t j k) *
        crossRep Q z (update nb ℓ n) (update db ℓ d) i j := by
  simp only [crossRep, upB, upA, upN_pair, upD_pair, homog_mul]
  ring

end Rep

/-! ## Lines and first Taylor coefficients -/

section Line

/-- The line `ε ↦ z + ε v` as a point with coordinates in `K[ε]`. -/
noncomputable def linePt (z v : Fin 11 → K) : Fin 11 → Polynomial K :=
  fun k ↦ Polynomial.C (z k) + Polynomial.C (v k) * Polynomial.X

/-- **First Taylor coefficient** of `p` at `z` in the direction `v`: the coefficient of `ε` in
`p(z + ε v)`. -/
noncomputable def lineCoeff (z v : Fin 11 → K) (p : MvPolynomial (Fin 11) K) : K :=
  (aeval (linePt z v) p).coeff 1

theorem eval_zero_aeval_linePt (z v : Fin 11 → K) (p : MvPolynomial (Fin 11) K) :
    (aeval (linePt z v) p).eval 0 = eval z p := by
  have := comp_aeval_apply (f := linePt z v) (Polynomial.aeval (0 : K)) p
  rw [Polynomial.coe_aeval_eq_eval] at this
  rw [this]
  have hz : (fun k ↦ Polynomial.eval 0 (linePt z v k)) = z := by
    funext k; simp [linePt]
  rw [hz]
  rfl

theorem coeff_zero_aeval_linePt (z v : Fin 11 → K) (p : MvPolynomial (Fin 11) K) :
    (aeval (linePt z v) p).coeff 0 = eval z p := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_aeval_linePt]

/-- The first Taylor coefficient is the directional derivative `∑ₖ vₖ ∂ₖp(z)`. -/
theorem lineCoeff_eq_sum_pderiv (z v : Fin 11 → K) (p : MvPolynomial (Fin 11) K) :
    lineCoeff z v p = ∑ k, v k * eval z (pderiv k p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineCoeff]
  | add p q hp hq =>
    simp only [lineCoeff] at hp hq ⊢
    simp only [map_add, Polynomial.coeff_add, hp, hq, ← Finset.sum_add_distrib, mul_add]
  | mul_X p n hp =>
    simp only [lineCoeff] at hp ⊢
    have h1 : (aeval (linePt z v) p * linePt z v n).coeff 1 =
        (aeval (linePt z v) p).coeff 1 * z n + (aeval (linePt z v) p).coeff 0 * v n := by
      simp only [linePt, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        ← mul_assoc, Polynomial.coeff_mul_X]
    have hd : ∀ k, eval z (pderiv k (p * X n)) =
        eval z (pderiv k p) * z n + eval z p * (if k = n then 1 else 0) := by
      intro k
      by_cases hk : k = n
      · subst hk; simp [Derivation.leibniz]; ring
      · simp [Derivation.leibniz, pderiv_X_of_ne (Ne.symm hk), hk, mul_comm]
    rw [map_mul, aeval_X, h1, hp, coeff_zero_aeval_linePt]
    simp only [hd, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

end Line

/-! ## Lemma C -/

section LemmaC

variable {Q : (Fin 8 → K) → K}

/-- **Lemma C, line form** (`o2-conjecture-E.md` §3.1, §8 item 5): if every cross polynomial of
`Q` vanishes and the lower cube `ℓ` of `z` lies in the singular locus (`B_ℓ(z) = A_ℓ(z) = 0`),
then for every direction `v` the blown-up cross with the pair of cube `ℓ` replaced by the first
Taylor coefficients `(−∂_v B_ℓ, ∂_v A_ℓ)` vanishes. -/
theorem crossRep_lineCoeff_eq_zero (hCV : CrossVanish Q) {z : Fin 11 → K} {ℓ : Fin 4}
    (hB : eval z (lowerB Q ℓ) = 0) (hA : eval z (lowerA Q ℓ) = 0) (v : Fin 11 → K)
    (i j : Fin 4) :
    crossRep Q z (update (fun m ↦ -eval z (lowerB Q m)) ℓ (-lineCoeff z v (lowerB Q ℓ)))
      (update (fun m ↦ eval z (lowerA Q m)) ℓ (lineCoeff z v (lowerA Q ℓ))) i j = 0 := by
  set φ := aeval (R := K) (linePt z v) with hφ
  set nb : Fin 4 → Polynomial K := fun m ↦ -φ (lowerB Q m) with hnb
  set db : Fin 4 → Polynomial K := fun m ↦ φ (lowerA Q m) with hdb
  -- Step 1: the cross vanishes along the line.
  have h1 : crossRep Q (linePt z v) nb db i j = 0 := by
    have := aeval_crossPoly (Q := Q) φ i j
    rw [hCV i j, map_zero] at this
    simpa only [hφ, aeval_X] using this.symm
  -- Step 2: the pair of cube `ℓ` is divisible by `ε`.
  have hsplit : ∀ p : Polynomial K, p.coeff 0 = 0 → p = Polynomial.X * p.divX := by
    intro p hp
    conv_lhs => rw [← Polynomial.divX_mul_X_add p]
    rw [hp, map_zero, add_zero, mul_comm]
  have hn : nb ℓ = Polynomial.X * (nb ℓ).divX := hsplit _ (by
    rw [hnb]; simp only [Polynomial.coeff_neg, hφ, coeff_zero_aeval_linePt, hB, neg_zero])
  have hd : db ℓ = Polynomial.X * (db ℓ).divX := hsplit _ (by
    rw [hdb]; simp only [hφ, coeff_zero_aeval_linePt, hA])
  have h2 : crossRep Q (linePt z v) (update nb ℓ (nb ℓ).divX) (update db ℓ (db ℓ).divX) i j =
      0 := by
    have e := crossRep_pair_mul (Q := Q) (linePt z v) nb db ℓ Polynomial.X (nb ℓ).divX
      (db ℓ).divX i j
    rw [← hn, ← hd, update_eq_self, update_eq_self, h1] at e
    exact (mul_eq_zero.mp e.symm).resolve_left
      (mul_ne_zero (prod_pairW_ne_zero Polynomial.X_ne_zero ℓ i)
        (prod_pairW_ne_zero Polynomial.X_ne_zero ℓ j))
  -- Step 3: evaluate at `ε = 0`.
  have h3 := congrArg (Polynomial.aeval (0 : K)) h2
  rw [map_crossRep, map_zero] at h3
  convert h3 using 2
  · funext k; simp [linePt]
  · funext m
    by_cases hm : m = ℓ
    · subst hm
      simp only [update_self, Polynomial.coe_aeval_eq_eval, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_divX, hnb, Polynomial.coeff_neg, lineCoeff, hφ]
    · simp only [update_of_ne hm, Polynomial.coe_aeval_eq_eval, hnb, Polynomial.eval_neg, hφ,
        eval_zero_aeval_linePt]
  · funext m
    by_cases hm : m = ℓ
    · subst hm
      simp only [update_self, Polynomial.coe_aeval_eq_eval, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_divX, hdb, lineCoeff, hφ]
    · simp only [update_of_ne hm, Polynomial.coe_aeval_eq_eval, hdb, hφ,
        eval_zero_aeval_linePt]

/-- **Lemma C** (`o2-conjecture-E.md` §3.1, first-Taylor-coefficient form): if every cross
polynomial of `Q` vanishes, the lower cube `ℓ` of `z` lies in the singular locus, and the
differentials of `B_ℓ` and `A_ℓ` at `z` are independent (a nonzero `2 × 2` minor of the
Jacobian, columns `k₁, k₂`), then the blown-up cross `C^{(ℓ)}_{ij}(z; n, d)` vanishes for every
pair `(n, d) ∈ K²`. -/
theorem crossRep_eq_zero_of_minor (hCV : CrossVanish Q) {z : Fin 11 → K} {ℓ : Fin 4}
    (hB : eval z (lowerB Q ℓ) = 0) (hA : eval z (lowerA Q ℓ) = 0) {k₁ k₂ : Fin 11}
    (hminor : eval z (pderiv k₁ (lowerB Q ℓ)) * eval z (pderiv k₂ (lowerA Q ℓ)) -
      eval z (pderiv k₂ (lowerB Q ℓ)) * eval z (pderiv k₁ (lowerA Q ℓ)) ≠ 0)
    (n d : K) (i j : Fin 4) :
    crossRep Q z (update (fun m ↦ -eval z (lowerB Q m)) ℓ n)
      (update (fun m ↦ eval z (lowerA Q m)) ℓ d) i j = 0 := by
  set b₁ := eval z (pderiv k₁ (lowerB Q ℓ))
  set b₂ := eval z (pderiv k₂ (lowerB Q ℓ))
  set a₁ := eval z (pderiv k₁ (lowerA Q ℓ))
  set a₂ := eval z (pderiv k₂ (lowerA Q ℓ))
  set Δ := b₁ * a₂ - b₂ * a₁ with hΔ
  have hk : k₁ ≠ k₂ := by
    rintro rfl
    exact hminor (by ring)
  set α := (-n * a₂ - b₂ * d) / Δ
  set β := (b₁ * d + n * a₁) / Δ
  set v : Fin 11 → K := fun k ↦ α * (Pi.single k₁ (1 : K) : Fin 11 → K) k +
    β * (Pi.single k₂ (1 : K) : Fin 11 → K) k
  have hline : ∀ p : MvPolynomial (Fin 11) K,
      lineCoeff z v p = α * eval z (pderiv k₁ p) + β * eval z (pderiv k₂ p) := by
    intro p
    rw [lineCoeff_eq_sum_pderiv]
    simp only [v, add_mul, Finset.sum_add_distrib, mul_assoc]
    simp [Pi.single_apply]
  have hn : -lineCoeff z v (lowerB Q ℓ) = n := by
    rw [hline]
    simp only [α, β]
    field_simp
    ring
  have hd : lineCoeff z v (lowerA Q ℓ) = d := by
    rw [hline]
    simp only [α, β]
    field_simp
    ring
  have := crossRep_lineCoeff_eq_zero hCV hB hA v i j
  rwa [hn, hd] at this

end LemmaC

end IntegrableSystems.CubeType.ConjE
