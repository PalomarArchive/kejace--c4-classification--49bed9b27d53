module

public import IntegrableSystems.Classification.CubeTypeConjEStar

/-!
# Conjecture E, Lemma F: factors of the eliminant of an upper cube

# Conjecture E, Lemma F: factors of the eliminant of an upper cube

Lemma F of `docs/conjectures/o2-conjecture-E.md` (Round 2, §R4). For an upper cube `d`
(index `i = d − 1`) write `UB_d = upperB`, `UA_d = upperA` for its two cleared forms and
`g_d = gcd(UB_d, UA_d)` for its eliminant. Each of the three lower cubes `ℓ ∋ d` has one
**private** face variable `x_ab` (`a, b ≠ d`; `privCoord i k`), read by no other entry of
up-`d`, at slot `privSlot i k` of the cube; `D^{priv}_ℓ` is the split determinant of `R` at
that slot, evaluated at the data of cube `ℓ`
(`rename (lowerCoord ℓ) (splitDet R (privSlot i k))`).

* `lemmaF` (**Lemma F**): for `R` irreducible, multiaffine, depending on `X₄, X₅, X₆, X₇`, over a
  field of characteristic zero, every irreducible `h` dividing both `UB_d` and `UA_d` (every
  irreducible factor of `g_d`) divides `D^{priv}_ℓ` for one of the three lower cubes `ℓ ∋ d`.
* `lemmaF_free`: such an `h` does not involve any of the three private variables (the note's
  "`g_d` is free of the face variables `x_ab` with `a, b ≠ d`", R4 degree count).

Proof (algebraic; it replaces the note's rank/dimension argument). Each lower pair is affine in
its private variable `u`: `(−B_ℓ, A_ℓ) = (n⁰ + n¹u, d⁰ + d¹u)` with `n⁰d¹ − n¹d⁰ = D^{priv}_ℓ`
(`pair_split`), and the upper forms are linear in each pair (`homog_update_pair`).
* If `h` involves the private variable `u` of cube `k` (`false_of_involves`): eliminating `u`
  between `UB = β₀ + β₁u`, `UA = α₀ + α₁u` gives `h ∣ α₁β₀ − β₁α₀`, which is free of `u`, so it
  is `0`; it equals `D^{priv}_ℓ · Δ`, so `Δ = 0`, where `Δ` is the split determinant of `R` at the
  pencil slot evaluated on the upper face; the sweep of `CubeTypeConjELemmaB` (`stage`) then
  gives `splitDet R s = 0`, contradicting irreducibility (`splitDet_ne_zero`).
* If `h` involves no private variable and divides no `D^{priv}_ℓ` (`false_of_free`): peeling the
  three pairs (`dvd_of_dvd_pair`) shows that `h` divides the sixteen basis forms (pairs `(1, 0)`
  or `(0, 1)`), hence every upper form (`dvd_upPsi_of_basis`), in particular
  `rename (upperCoord i) R`; transporting back with `killCompl` contradicts irreducibility of
  `R` and `X₇ ∈ R`.

Relation to the note: the note assumes `P` irreducible of full support and GA, and remarks that
GA is not used; here GA is not assumed, full support is weakened to `X₄, X₅, X₆, X₇ ∈ vars R`,
and the field has characteristic zero (the note's setting). The divisibility is stated for
irreducible common factors of `UB_d, UA_d`, which are the irreducible factors of `g_d`.
Not formalized: the simple/clustered classification and Theorem G.

Scope: Lemma F only. Not Conjecture E, not O2 or BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.ConjE

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Pair linearity and freeness of homogenizations -/

section Homog

/-- **Pair linearity**: the homogenization is linear in the pair of each slot `s`,
`P^h(…, (a, b), …) = a · P^h(…, (1, 0), …) + b · P^h(…, (0, 1), …)`. -/
theorem homog_update_pair {A : Type*} [CommRing A] [Algebra K A] (Q : (Fin 8 → K) → K)
    (n d : Fin 8 → A) (s : Fin 8) (a b : A) :
    homog Q (update n s a) (update d s b) =
      a * homog Q (update n s 1) (update d s 0) + b * homog Q (update n s 0) (update d s 1) := by
  classical
  simp only [homog, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsub (x y : A) :
      (fun j ↦ update d s x j - update n s y j) = update (d - n) s (x - y) := by
    ext j; by_cases hj : j = s
    · subst hj; simp
    · simp [update_of_ne hj]
  have key (x y : A) :
      (∏ j ∈ S, update n s y j) * ∏ j ∈ Sᶜ, (update d s x j - update n s y j) =
        (if s ∈ S then y else x - y) *
          ((∏ j ∈ S \ {s}, n j) * ∏ j ∈ Sᶜ \ {s}, (d - n) j) := by
    have := hsub x y
    rw [show (∏ j ∈ Sᶜ, (update d s x j - update n s y j)) =
        ∏ j ∈ Sᶜ, update (d - n) s (x - y) j from by rw [← this]]
    by_cases hs : s ∈ S
    · have hs' : s ∉ Sᶜ := by simpa using hs
      rw [Finset.prod_update_of_mem hs, Finset.prod_update_of_notMem hs',
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem hs']
      simp only [hs, ↓reduceIte]
      ring
    · have hs' : s ∈ Sᶜ := by simpa using hs
      rw [Finset.prod_update_of_notMem hs, Finset.prod_update_of_mem hs',
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem hs]
      simp only [hs, ↓reduceIte]
      ring
  rw [key, key, key]
  split_ifs <;> ring

/-- A partial derivative kills a homogenization whose entries it kills. -/
theorem pderiv_homog_eq_zero (Q : (Fin 8 → K) → K) {σ : Type*} {n d : Fin 8 → MvPolynomial σ K}
    {p : σ} (hn : ∀ j, pderiv p (n j) = 0) (hd : ∀ j, pderiv p (d j) = 0) :
    pderiv p (homog Q n d) = 0 := by
  have hU := map_homog (Q := Q) (aeval (Sum.elim n d))
    (fun j ↦ (X (Sum.inl j) : MvPolynomial (Fin 8 ⊕ Fin 8) K)) fun j ↦ X (Sum.inr j)
  simp only [aeval_X, Sum.elim_inl, Sum.elim_inr] at hU
  rw [← hU, derivation_aeval]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rcases a with a | a <;> simp [hn, hd]

end Homog

/-! ## Divisibility by a factor free of one variable -/

section Divisibility

variable {σ : Type*}

/-- If `h` is free of `X_p` and divides `a + X_p b` with `a, b` free of `X_p`, it divides `a`
and `b`. -/
theorem dvd_of_dvd_add_X_mul {h a b : MvPolynomial σ K} {p : σ} (hh : pderiv p h = 0)
    (ha : pderiv p a = 0) (hb : pderiv p b = 0) (hd : h ∣ a + X p * b) : h ∣ a ∧ h ∣ b := by
  obtain ⟨q, hq⟩ := hd
  have e := congrArg (pderiv p) hq
  simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_self, ha, hb, hh] at e
  have hb' : b = h * pderiv p q := by linear_combination e
  refine ⟨⟨q - X p * pderiv p q, ?_⟩, ⟨pderiv p q, hb'⟩⟩
  linear_combination hq - X p * hb'

/-- **Peeling one pair.** Let `h` be prime and free of `X_p`, and let
`(n, d) = (n⁰ + n¹X_p, d⁰ + d¹X_p)` with all coefficients and `Φ₁, Φ₀` free of `X_p`. If
`h ∣ n Φ₁ + d Φ₀` and `h ∤ n⁰d¹ − n¹d⁰`, then `h ∣ Φ₁` and `h ∣ Φ₀`. -/
theorem dvd_of_dvd_pair {h n₀ n₁ d₀ d₁ Φ₁ Φ₀ : MvPolynomial σ K} {p : σ} (hp : Prime h)
    (hh : pderiv p h = 0) (h0 : pderiv p n₀ = 0) (h1 : pderiv p n₁ = 0)
    (h2 : pderiv p d₀ = 0) (h3 : pderiv p d₁ = 0) (h4 : pderiv p Φ₁ = 0)
    (h5 : pderiv p Φ₀ = 0) (hD : ¬ h ∣ n₀ * d₁ - n₁ * d₀)
    (hd : h ∣ (n₀ + n₁ * X p) * Φ₁ + (d₀ + d₁ * X p) * Φ₀) : h ∣ Φ₁ ∧ h ∣ Φ₀ := by
  have e : (n₀ + n₁ * X p) * Φ₁ + (d₀ + d₁ * X p) * Φ₀ =
      (n₀ * Φ₁ + d₀ * Φ₀) + X p * (n₁ * Φ₁ + d₁ * Φ₀) := by ring
  rw [e] at hd
  have hfree : ∀ u v w x : MvPolynomial σ K, pderiv p u = 0 → pderiv p v = 0 →
      pderiv p w = 0 → pderiv p x = 0 → pderiv p (u * v + w * x) = 0 := by
    intro u v w x hu hv hw hx
    simp [Derivation.leibniz, hu, hv, hw, hx]
  obtain ⟨ha, hb⟩ := dvd_of_dvd_add_X_mul hh (hfree _ _ _ _ h0 h4 h2 h5)
    (hfree _ _ _ _ h1 h4 h3 h5) hd
  have c1 : h ∣ (n₀ * d₁ - n₁ * d₀) * Φ₁ := by
    have := dvd_sub (dvd_mul_of_dvd_right ha d₁) (dvd_mul_of_dvd_right hb d₀)
    convert this using 1; ring
  have c0 : h ∣ (n₀ * d₁ - n₁ * d₀) * Φ₀ := by
    have := dvd_sub (dvd_mul_of_dvd_right hb n₀) (dvd_mul_of_dvd_right ha n₁)
    convert this using 1; ring
  exact ⟨(hp.dvd_or_dvd c1).resolve_left hD, (hp.dvd_or_dvd c0).resolve_left hD⟩

/-- In characteristic zero, a polynomial killed by `∂_p` has degree `0` in `X_p`. -/
theorem degreeOf_eq_zero_of_pderiv [CharZero K] {g : MvPolynomial σ K} {p : σ}
    (hg : pderiv p g = 0) : g.degreeOf p = 0 := by
  classical
  by_contra hne
  obtain ⟨m, hm, hmp⟩ : ∃ m ∈ g.support, m p ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hne
    rw [degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ (hc m hm).le)
  have hc := coeff_pderiv (i := p) g (m - Finsupp.single p 1)
  have hm' : m - Finsupp.single p 1 + Finsupp.single p 1 = m := by
    ext b
    by_cases hb : b = p
    · subst hb; simp; omega
    · simp [Ne.symm hb]
  rw [hm', hg] at hc
  have hne' : (((m - Finsupp.single p 1 : σ →₀ ℕ) p : ℕ) : K) + 1 ≠ 0 :=
    Nat.cast_add_one_ne_zero _
  apply mem_support_iff.mp hm
  refine (mul_eq_zero.mp ?_).resolve_right hne'
  rw [← hc]
  simp

/-- In characteristic zero, a polynomial free of `X_p` that is divisible by a polynomial
involving `X_p` is zero. -/
theorem eq_zero_of_dvd_of_pderiv [CharZero K] {h g : MvPolynomial σ K} {p : σ}
    (hh : pderiv p h ≠ 0) (hg : pderiv p g = 0) (hd : h ∣ g) : g = 0 := by
  by_contra hg0
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := right_ne_zero_of_mul hg0
  have hh0 : h ≠ 0 := left_ne_zero_of_mul hg0
  have e := degreeOf_eq_zero_of_pderiv hg
  rw [degreeOf_mul_eq hh0 hq] at e
  apply hh
  apply pderiv_eq_zero_of_notMem_vars
  rw [mem_vars_iff_degreeOf_ne_zero]
  omega

end Divisibility

/-! ## Upper forms with explicit pairs -/

section Upper

/-- The slot of an upper face holding the pair of its `k`-th lower cube. -/
def pslot : Fin 3 → Fin 8 := ![4, 5, 6]

/-- The upper form of face `i` with the pairs `(a k, b k)` of its three lower cubes and last
pair `(c, e)`. -/
noncomputable def upPsi (Q : (Fin 8 → K) → K) (i : Fin 4) (a b : Fin 3 → MvPolynomial (Fin 11) K)
    (c e : MvPolynomial (Fin 11) K) : MvPolynomial (Fin 11) K :=
  homog Q ![X (rawIdx i 0), X (rawIdx i 1), X (rawIdx i 2), X (rawIdx i 3), a 0, a 1, a 2, c]
    ![1, 1, 1, 1, b 0, b 1, b 2, e]

/-- The true numerators `−B_ℓ` of the three lower cubes of face `i`. -/
noncomputable def trueN (Q : (Fin 8 → K) → K) (i : Fin 4) : Fin 3 → MvPolynomial (Fin 11) K :=
  fun k ↦ -lowerB Q (upperLow i k)

/-- The true denominators `A_ℓ` of the three lower cubes of face `i`. -/
noncomputable def trueD (Q : (Fin 8 → K) → K) (i : Fin 4) : Fin 3 → MvPolynomial (Fin 11) K :=
  fun k ↦ lowerA Q (upperLow i k)

variable {Q : (Fin 8 → K) → K}

theorem upperB_eq_upPsi (i : Fin 4) : upperB Q i = upPsi Q i (trueN Q i) (trueD Q i) 0 1 := by
  fin_cases i <;> rfl

theorem upperA_eq_upPsi (i : Fin 4) : upperA Q i = upPsi Q i (trueN Q i) (trueD Q i) 1 0 := by
  fin_cases i <;> rfl

/-- Linearity of `upPsi` in the pair of lower cube `k`. -/
theorem upPsi_pair (i : Fin 4) (a b : Fin 3 → MvPolynomial (Fin 11) K)
    (c e : MvPolynomial (Fin 11) K) (k : Fin 3) (x y : MvPolynomial (Fin 11) K) :
    upPsi Q i (update a k x) (update b k y) c e =
      x * upPsi Q i (update a k 1) (update b k 0) c e +
        y * upPsi Q i (update a k 0) (update b k 1) c e := by
  have hn : ∀ x : MvPolynomial (Fin 11) K,
      (![X (rawIdx i 0), X (rawIdx i 1), X (rawIdx i 2), X (rawIdx i 3), update a k x 0,
        update a k x 1, update a k x 2, c] : Fin 8 → MvPolynomial (Fin 11) K) =
      update ![X (rawIdx i 0), X (rawIdx i 1), X (rawIdx i 2), X (rawIdx i 3), a 0, a 1, a 2, c]
        (pslot k) x := by
    intro x; funext j; fin_cases k <;> fin_cases j <;> simp [pslot]
  have hd : ∀ y : MvPolynomial (Fin 11) K,
      (![1, 1, 1, 1, update b k y 0, update b k y 1, update b k y 2, e] :
        Fin 8 → MvPolynomial (Fin 11) K) =
      update ![1, 1, 1, 1, b 0, b 1, b 2, e] (pslot k) y := by
    intro y; funext j; fin_cases k <;> fin_cases j <;> simp [pslot]
  simp only [upPsi, hn, hd]
  exact homog_update_pair Q _ _ _ x y

/-- Linearity of `upPsi` in the last pair. -/
theorem upPsi_last (i : Fin 4) (a b : Fin 3 → MvPolynomial (Fin 11) K)
    (x y : MvPolynomial (Fin 11) K) :
    upPsi Q i a b x y = x * upPsi Q i a b 1 0 + y * upPsi Q i a b 0 1 := by
  have hn : ∀ x : MvPolynomial (Fin 11) K,
      (![X (rawIdx i 0), X (rawIdx i 1), X (rawIdx i 2), X (rawIdx i 3), a 0, a 1, a 2, x] :
        Fin 8 → MvPolynomial (Fin 11) K) =
      update ![X (rawIdx i 0), X (rawIdx i 1), X (rawIdx i 2), X (rawIdx i 3), a 0, a 1, a 2, 0]
        7 x := by
    intro x; funext j; fin_cases j <;> rfl
  have hd : ∀ y : MvPolynomial (Fin 11) K,
      (![1, 1, 1, 1, b 0, b 1, b 2, y] : Fin 8 → MvPolynomial (Fin 11) K) =
      update ![1, 1, 1, 1, b 0, b 1, b 2, 0] 7 y := by
    intro y; funext j; fin_cases j <;> rfl
  have := homog_update_pair Q
    ![X (rawIdx i 0), X (rawIdx i 1), X (rawIdx i 2), X (rawIdx i 3), a 0, a 1, a 2, 0]
    ![1, 1, 1, 1, b 0, b 1, b 2, 0] 7 x y
  rw [← hn, ← hd, ← hn, ← hd, ← hn, ← hd] at this
  exact this

/-- Basis numerators: `true ↦ 1` (the pair `(1, 0)`, value `∞`), `false ↦ 0`. -/
noncomputable def bn {σ : Type*} (t : Bool) : MvPolynomial σ K := if t then 1 else 0

/-- Basis denominators: `true ↦ 0`, `false ↦ 1`. -/
noncomputable def bd {σ : Type*} (t : Bool) : MvPolynomial σ K := if t then 0 else 1

/-- **Closure**: a polynomial dividing the sixteen basis forms divides every upper form. -/
theorem dvd_upPsi_of_basis (i : Fin 4) {g : MvPolynomial (Fin 11) K}
    (hg : ∀ t₀ t₁ t₂ t₇ : Bool,
      g ∣ upPsi Q i ![bn t₀, bn t₁, bn t₂] ![bd t₀, bd t₁, bd t₂] (bn t₇) (bd t₇))
    (a b : Fin 3 → MvPolynomial (Fin 11) K) (c e : MvPolynomial (Fin 11) K) :
    g ∣ upPsi Q i a b c e := by
  have step : ∀ (k : Fin 3) (a b : Fin 3 → MvPolynomial (Fin 11) K) (c e x y : MvPolynomial (Fin 11) K),
      g ∣ upPsi Q i (update a k 1) (update b k 0) c e →
      g ∣ upPsi Q i (update a k 0) (update b k 1) c e →
      g ∣ upPsi Q i (update a k x) (update b k y) c e := by
    intro k a b c e x y h1 h0
    rw [upPsi_pair]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h0 _)
  have e7 : ∀ t₀ t₁ t₂ (c e : MvPolynomial (Fin 11) K),
      g ∣ upPsi Q i ![bn t₀, bn t₁, bn t₂] ![bd t₀, bd t₁, bd t₂] c e := by
    intro t₀ t₁ t₂ c e
    rw [upPsi_last]
    exact dvd_add (dvd_mul_of_dvd_right (hg t₀ t₁ t₂ true) _)
      (dvd_mul_of_dvd_right (hg t₀ t₁ t₂ false) _)
  have e2 : ∀ t₀ t₁ (x y c e : MvPolynomial (Fin 11) K),
      g ∣ upPsi Q i ![bn t₀, bn t₁, x] ![bd t₀, bd t₁, y] c e := by
    intro t₀ t₁ x y c e
    have hv : ∀ (u : MvPolynomial (Fin 11) K) (v : Fin 3 → MvPolynomial (Fin 11) K),
        (![v 0, v 1, u] : Fin 3 → _) = update v 2 u := by
      intro u v; funext j; fin_cases j <;> simp
    have := step 2 ![bn t₀, bn t₁, 0] ![bd t₀, bd t₁, 0] c e x y
    rw [← hv, ← hv, ← hv, ← hv, ← hv, ← hv] at this
    exact this (by simpa [bn, bd] using e7 t₀ t₁ true c e)
      (by simpa [bn, bd] using e7 t₀ t₁ false c e)
  have e1 : ∀ t₀ (x y x' y' c e : MvPolynomial (Fin 11) K),
      g ∣ upPsi Q i ![bn t₀, x', x] ![bd t₀, y', y] c e := by
    intro t₀ x y x' y' c e
    have hv : ∀ (u : MvPolynomial (Fin 11) K) (v : Fin 3 → MvPolynomial (Fin 11) K),
        (![v 0, u, v 2] : Fin 3 → _) = update v 1 u := by
      intro u v; funext j; fin_cases j <;> simp
    have := step 1 ![bn t₀, 0, x] ![bd t₀, 0, y] c e x' y'
    rw [← hv, ← hv, ← hv, ← hv, ← hv, ← hv] at this
    exact this (by simpa [bn, bd] using e2 t₀ true x y c e)
      (by simpa [bn, bd] using e2 t₀ false x y c e)
  have := step 0 a b c e (a 0) (b 0)
  rw [update_eq_self, update_eq_self] at this
  refine this ?_ ?_
  · convert e1 true (a 2) (b 2) (a 1) (b 1) c e using 2 <;> funext j <;> fin_cases j <;>
      simp [bn, bd]
  · convert e1 false (a 2) (b 2) (a 1) (b 1) c e using 2 <;> funext j <;> fin_cases j <;>
      simp [bn, bd]

end Upper

/-! ## Private variables of an upper face -/

section Private

variable {R : MvPolynomial (Fin 8) K}

/-- Coordinate bookkeeping for the private variables of upper face `i`: the `k`-th lower cube
`upperLow i k` reads its private coordinate `p k` at slot `m k ≠ 7`; no raw entry of the face and
no other lower cube of the face reads `p k`; and the coordinates of `K¹¹` are those read by
`upperCoord i` together with the three `p k`. -/
structure PrivData (i : Fin 4) (p : Fin 3 → Fin 11) (m : Fin 3 → Fin 8) : Prop where
  pm : ∀ k, lowerCoord (upperLow i k) (m k) = p k
  m7 : ∀ k, m k ≠ 7
  raw : ∀ k j, rawIdx i j ≠ p k
  priv : ∀ k k', k' ≠ k → ∀ j, j ≠ 7 → lowerCoord (upperLow i k') j ≠ p k
  cover : ∀ v, (∃ j, upperCoord i j = v) ∨ ∃ k, p k = v

theorem lowerVec_apply (c : MvPolynomial (Fin 11) K) (ℓ : Fin 4) {j : Fin 8} (hj : j ≠ 7) :
    lowerVec c ℓ j = X (lowerCoord ℓ j) := by
  fin_cases ℓ <;> fin_cases j <;> first | exact absurd rfl hj | rfl

theorem lowerVec_seven (c : MvPolynomial (Fin 11) K) (ℓ : Fin 4) : lowerVec c ℓ 7 = c := by
  fin_cases ℓ <;> rfl

/-- A lower cube that does not read `X_p` has `B_ℓ` and `A_ℓ` free of `X_p`. -/
theorem pderiv_lower_eq_zero (Q : (Fin 8 → K) → K) {ℓ : Fin 4} {p : Fin 11}
    (hp : ∀ j, j ≠ 7 → lowerCoord ℓ j ≠ p) :
    pderiv p (lowerB Q ℓ) = 0 ∧ pderiv p (lowerA Q ℓ) = 0 := by
  have hv : ∀ c : MvPolynomial (Fin 11) K, pderiv p c = 0 → ∀ j, pderiv p (lowerVec c ℓ j) = 0 := by
    intro c hc j
    by_cases hj : j = 7
    · subst hj; rw [lowerVec_seven]; exact hc
    · rw [lowerVec_apply _ _ hj]; exact pderiv_X_of_ne (hp j hj)
  have h1 : ∀ j, pderiv p ((1 : Fin 8 → MvPolynomial (Fin 11) K) j) = 0 := by simp
  have hB : pderiv p (lowerB Q ℓ) = 0 := pderiv_homog_eq_zero Q (hv 0 (by simp)) h1
  refine ⟨hB, ?_⟩
  rw [lowerA, map_sub, pderiv_homog_eq_zero Q (hv 1 (by simp)) h1, hB, sub_zero]

theorem lowerB_eq_rename [Infinite K] (hR : PolyMA R) (ℓ : Fin 4) :
    lowerB (evalP R) ℓ = rename (lowerCoord ℓ) (constPoly R) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerB (multiAffine_evalP hR), eval_rename, ← eval_constPoly]
  exact eval_constPoly_congr fun j hj ↦ by rw [lowerFace_apply _ _ hj]; rfl

theorem lowerA_eq_rename [Infinite K] (hR : PolyMA R) (ℓ : Fin 4) :
    lowerA (evalP R) ℓ = rename (lowerCoord ℓ) (slopePoly R) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerA (multiAffine_evalP hR), eval_rename, ← eval_slopePoly]
  exact eval_slopePoly_congr' fun j hj ↦ by rw [lowerFace_apply _ _ hj]; rfl

/-- **The pair of a lower cube in its private variable**: `(−B_ℓ, A_ℓ) = (n⁰ + n¹X_p,
d⁰ + d¹X_p)` with `n⁰, n¹, d⁰, d¹` free of `X_p` and `n⁰d¹ − n¹d⁰` the split determinant
`D^{priv}_ℓ`. -/
theorem pair_split [Infinite K] (hR : PolyMA R) (ℓ : Fin 4) {m : Fin 8} (hm : m ≠ 7) :
    ∃ n₀ n₁ d₀ d₁ : MvPolynomial (Fin 11) K,
      -lowerB (evalP R) ℓ = n₀ + n₁ * X (lowerCoord ℓ m) ∧
      lowerA (evalP R) ℓ = d₀ + d₁ * X (lowerCoord ℓ m) ∧
      pderiv (lowerCoord ℓ m) n₀ = 0 ∧ pderiv (lowerCoord ℓ m) n₁ = 0 ∧
      pderiv (lowerCoord ℓ m) d₀ = 0 ∧ pderiv (lowerCoord ℓ m) d₁ = 0 ∧
      n₀ * d₁ - n₁ * d₀ = rename (lowerCoord ℓ) (splitDet R m) := by
  obtain ⟨a0, a1, b0, b1⟩ := vars_split_subset (R := R) (t := m)
  have hfree : ∀ g : MvPolynomial (Fin 8) K, g.vars ⊆ (R.vars.erase m).erase 7 →
      pderiv (lowerCoord ℓ m) (rename (lowerCoord ℓ) g) = 0 := by
    intro g hg
    rw [pderiv_rename (lowerCoord_injective ℓ), pderiv_eq_zero_of_notMem_vars, map_zero]
    intro hm'
    have := hg hm'
    simp at this
  refine ⟨-rename (lowerCoord ℓ) (splitB₀ R m), -rename (lowerCoord ℓ) (splitB₁ R m),
    rename (lowerCoord ℓ) (splitA₀ R m), rename (lowerCoord ℓ) (splitA₁ R m), ?_, ?_,
    by rw [map_neg, hfree _ b0, neg_zero], by rw [map_neg, hfree _ b1, neg_zero], hfree _ a0,
    hfree _ a1, ?_⟩
  · rw [lowerB_eq_rename hR, constPoly_eq_split hR hm]
    simp only [map_add, map_mul, rename_X]
    ring
  · rw [lowerA_eq_rename hR, slopePoly_eq_split hR hm]
    simp only [map_add, map_mul, rename_X]
  · simp only [splitDet, map_sub, map_mul]
    ring

variable {i : Fin 4} {p : Fin 3 → Fin 11} {m : Fin 3 → Fin 8}

/-- The true pair of cube `k'` is free of the private variable of cube `k ≠ k'`. -/
theorem pderiv_true_eq_zero (hd : PrivData i p m) {k k' : Fin 3} (hk : k' ≠ k) :
    pderiv (p k) (trueN (evalP R) i k') = 0 ∧ pderiv (p k) (trueD (evalP R) i k') = 0 := by
  obtain ⟨h1, h2⟩ := pderiv_lower_eq_zero (evalP R) (ℓ := upperLow i k') (hd.priv k k' hk)
  exact ⟨by rw [trueN, map_neg, h1, neg_zero], h2⟩

/-- `upPsi` is free of `X_p` when all its pairs are. -/
theorem pderiv_upPsi_eq_zero {Q : (Fin 8 → K) → K} {q : Fin 11} (hraw : ∀ j, rawIdx i j ≠ q)
    {a b : Fin 3 → MvPolynomial (Fin 11) K} {c e : MvPolynomial (Fin 11) K}
    (ha : ∀ k, pderiv q (a k) = 0) (hb : ∀ k, pderiv q (b k) = 0) (hc : pderiv q c = 0)
    (he : pderiv q e = 0) : pderiv q (upPsi Q i a b c e) = 0 := by
  refine pderiv_homog_eq_zero Q (fun j ↦ ?_) fun j ↦ ?_
  · fin_cases j <;> simp [pderiv_X_of_ne (hraw _), ha, hc]
  · fin_cases j <;> simp [hb, he]

theorem pderiv_bn {σ : Type*} (q : σ) (t : Bool) : pderiv q (bn (K := K) (σ := σ) t) = 0 := by
  cases t <;> simp [bn]

theorem pderiv_bd {σ : Type*} (q : σ) (t : Bool) : pderiv q (bd (K := K) (σ := σ) t) = 0 := by
  cases t <;> simp [bd]

/-- **One peeling step** (case "factor free of the private variable of cube `k`"). -/
theorem peel_step [Infinite K] (hR : PolyMA R) (hd : PrivData i p m) {h : MvPolynomial (Fin 11) K}
    (hp : Prime h) (k : Fin 3) (hk : pderiv (p k) h = 0)
    (hD : ¬ h ∣ rename (lowerCoord (upperLow i k)) (splitDet R (m k)))
    {a b : Fin 3 → MvPolynomial (Fin 11) K} (ha : a k = trueN (evalP R) i k)
    (hb : b k = trueD (evalP R) i k)
    (hfree : ∀ k', k' ≠ k → pderiv (p k) (a k') = 0 ∧ pderiv (p k) (b k') = 0)
    (hP : ∀ t₇, h ∣ upPsi (evalP R) i a b (bn t₇) (bd t₇)) :
    ∀ t t₇, h ∣ upPsi (evalP R) i (update a k (bn t)) (update b k (bd t)) (bn t₇) (bd t₇) := by
  obtain ⟨n₀, n₁, d₀, d₁, hn, hdd, f0, f1, f2, f3, hdet⟩ :=
    pair_split hR (upperLow i k) (hd.m7 k)
  rw [hd.pm k] at hn hdd f0 f1 f2 f3
  intro t t₇
  have hfree' : ∀ (x y : MvPolynomial (Fin 11) K), pderiv (p k) x = 0 → pderiv (p k) y = 0 →
      pderiv (p k) (upPsi (evalP R) i (update a k x) (update b k y) (bn t₇) (bd t₇)) = 0 := by
    intro x y hx hy
    refine pderiv_upPsi_eq_zero (fun j ↦ hd.raw k j) (fun k' ↦ ?_) (fun k' ↦ ?_)
      (pderiv_bn _ _) (pderiv_bd _ _)
    · by_cases h' : k' = k
      · subst h'; simpa using hx
      · rw [update_of_ne h']; exact (hfree k' h').1
    · by_cases h' : k' = k
      · subst h'; simpa using hy
      · rw [update_of_ne h']; exact (hfree k' h').2
  have hsplit := hP t₇
  rw [← update_eq_self k a, ← update_eq_self k b, upPsi_pair, ha, hb] at hsplit
  simp only [trueN, trueD] at hsplit
  rw [hn, hdd] at hsplit
  have := dvd_of_dvd_pair hp hk f0 f1 f2 f3 (hfree' 1 0 (by simp) (by simp))
    (hfree' 0 1 (by simp) (by simp)) (by rwa [hdet]) hsplit
  cases t
  · simpa [bn, bd] using this.2
  · simpa [bn, bd] using this.1

end Private

/-! ## Case: the factor is free of the three private variables -/

section Free

variable {R : MvPolynomial (Fin 8) K} {i : Fin 4} {p : Fin 3 → Fin 11} {m : Fin 3 → Fin 8}

theorem upperCoord_raw (i : Fin 4) :
    upperCoord i 0 = rawIdx i 0 ∧ upperCoord i 1 = rawIdx i 1 ∧ upperCoord i 2 = rawIdx i 2 ∧
      upperCoord i 3 = rawIdx i 3 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The basis forms in `K[X₀, …, X₇]`: `R` with the pairs of slots `4, …, 7` set to `(1, 0)`
(`true`) or `(0, 1)` (`false`); they are polynomials in `X₀, …, X₃`. -/
noncomputable def basisForm (Q : (Fin 8 → K) → K) (t₀ t₁ t₂ t₇ : Bool) : MvPolynomial (Fin 8) K :=
  homog Q ![X 0, X 1, X 2, X 3, bn t₀, bn t₁, bn t₂, bn t₇]
    ![1, 1, 1, 1, bd t₀, bd t₁, bd t₂, bd t₇]

theorem rename_basisForm (Q : (Fin 8 → K) → K) (i : Fin 4) (t₀ t₁ t₂ t₇ : Bool) :
    rename (upperCoord i) (basisForm Q t₀ t₁ t₂ t₇) =
      upPsi Q i ![bn t₀, bn t₁, bn t₂] ![bd t₀, bd t₁, bd t₂] (bn t₇) (bd t₇) := by
  obtain ⟨u0, u1, u2, u3⟩ := upperCoord_raw i
  rw [basisForm, map_homog, upPsi]
  congr 1 <;> funext j <;> fin_cases j <;>
    simp [u0, u1, u2, u3, bn, bd, apply_ite (rename (upperCoord i))]

theorem pderiv_basisForm (Q : (Fin 8 → K) → K) (t₀ t₁ t₂ t₇ : Bool) :
    pderiv 7 (basisForm Q t₀ t₁ t₂ t₇) = 0 := by
  refine pderiv_homog_eq_zero Q (fun j ↦ ?_) fun j ↦ ?_
  · fin_cases j <;> simp [pderiv_bn]
  · fin_cases j <;> simp [pderiv_bd]

/-- A multi-affine `R` is the homogenization of its values. -/
theorem eq_homog_X [Infinite K] (hR : PolyMA R) :
    R = homog (evalP R) (fun j ↦ (X j : MvPolynomial (Fin 8) K)) 1 := by
  apply MvPolynomial.funext
  intro x
  rw [eval_homog]
  simp only [eval_X, Pi.one_apply, map_one]
  exact (homog_one (multiAffine_evalP hR) x).symm

theorem rename_eq_upPsi [Infinite K] (hR : PolyMA R) (i : Fin 4) :
    rename (upperCoord i) R = upPsi (evalP R) i (fun k ↦ X (upperCoord i (pslot k))) (fun _ ↦ 1)
      (X (upperCoord i 7)) 1 := by
  obtain ⟨u0, u1, u2, u3⟩ := upperCoord_raw i
  conv_lhs => rw [eq_homog_X hR]
  rw [map_homog, upPsi]
  congr 1 <;> funext j <;> fin_cases j <;> simp [u0, u1, u2, u3, pslot]

/-- **No factor free of the private variables** (unless it divides a private split
determinant): if an irreducible `h` free of the three private variables of face `i` divides
both cleared forms of face `i` and none of the three `D^{priv}`, then `R` is not irreducible
with `X₇`. -/
theorem false_of_free [CharZero K] (hirr : Irreducible R) (hR : PolyMA R)
    (h7 : (7 : Fin 8) ∈ R.vars) (hd : PrivData i p m) {h : MvPolynomial (Fin 11) K}
    (hh : Irreducible h) (hfree : ∀ k, pderiv (p k) h = 0)
    (hD : ∀ k, ¬ h ∣ rename (lowerCoord (upperLow i k)) (splitDet R (m k)))
    (hB : h ∣ upperB (evalP R) i) (hA : h ∣ upperA (evalP R) i) : False := by
  have hp : Prime h := hh.prime
  have S0 : ∀ t₇, h ∣ upPsi (evalP R) i (trueN (evalP R) i) (trueD (evalP R) i) (bn t₇)
      (bd t₇) := by
    intro t₇
    cases t₇
    · simpa [bn, bd, upperB_eq_upPsi] using hB
    · simpa [bn, bd, upperA_eq_upPsi] using hA
  have S2 := peel_step hR hd hp 2 (hfree 2) (hD 2) rfl rfl
    (fun k' hk' ↦ pderiv_true_eq_zero hd hk') S0
  have S1 : ∀ t₂ t₁ t₇, h ∣ upPsi (evalP R) i
      (update (update (trueN (evalP R) i) 2 (bn t₂)) 1 (bn t₁))
      (update (update (trueD (evalP R) i) 2 (bd t₂)) 1 (bd t₁)) (bn t₇) (bd t₇) := by
    intro t₂
    refine peel_step hR hd hp 1 (hfree 1) (hD 1) (by simp) (by simp) (fun k' hk' ↦ ?_) (S2 t₂)
    fin_cases k'
    · simpa using pderiv_true_eq_zero hd (k := 1) (k' := 0) (by decide)
    · exact absurd rfl hk'
    · simp [pderiv_bn, pderiv_bd]
  have S00 : ∀ t₂ t₁ t₀ t₇, h ∣ upPsi (evalP R) i
      (update (update (update (trueN (evalP R) i) 2 (bn t₂)) 1 (bn t₁)) 0 (bn t₀))
      (update (update (update (trueD (evalP R) i) 2 (bd t₂)) 1 (bd t₁)) 0 (bd t₀))
      (bn t₇) (bd t₇) := by
    intro t₂ t₁
    refine peel_step hR hd hp 0 (hfree 0) (hD 0) (by simp) (by simp) (fun k' hk' ↦ ?_)
      (S1 t₂ t₁)
    fin_cases k'
    · exact absurd rfl hk'
    · simp [pderiv_bn, pderiv_bd]
    · simp [pderiv_bn, pderiv_bd]
  have hbasis : ∀ t₀ t₁ t₂ t₇, h ∣ upPsi (evalP R) i ![bn t₀, bn t₁, bn t₂]
      ![bd t₀, bd t₁, bd t₂] (bn t₇) (bd t₇) := by
    intro t₀ t₁ t₂ t₇
    convert S00 t₂ t₁ t₀ t₇ using 2 <;> funext k <;> fin_cases k <;> simp
  have hRren : h ∣ rename (upperCoord i) R := by
    rw [rename_eq_upPsi hR]
    exact dvd_upPsi_of_basis i hbasis _ _ _ _
  obtain ⟨q, hq⟩ := hRren
  set κ := killCompl (R := K) (upperCoord_injective i) with hκ
  have hRk : R = κ h * κ q := by
    have := congrArg κ hq
    rwa [hκ, killCompl_rename_app, map_mul] at this
  rcases hirr.isUnit_or_isUnit hRk with hu | hu
  · have hsub : (h.vars : Set (Fin 11)) ⊆ Set.range (upperCoord i) := by
      intro v hv
      rcases hd.cover v with ⟨j, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨j, rfl⟩
      · exfalso
        have := degreeOf_eq_zero_of_pderiv (hfree k)
        exact mem_vars_iff_degreeOf_ne_zero.mp hv this
    obtain ⟨h₀, rfl⟩ := exists_rename_eq_of_vars_subset_range h (upperCoord i)
      (upperCoord_injective i) hsub
    rw [hκ, killCompl_rename_app] at hu
    exact hh.not_isUnit (hu.map (rename (upperCoord i)))
  · have hR0 : R ≠ 0 := hirr.ne_zero
    have hh0 : κ h ≠ 0 := fun e ↦ hR0 (by rw [hRk, e, zero_mul])
    have hu0 : κ q ≠ 0 := hu.ne_zero
    have hdegu : (κ q).degreeOf 7 = 0 := by
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have hv0 : v ≠ 0 := fun e ↦ by rw [e, mul_zero] at hv; exact zero_ne_one hv
      have := congrArg (degreeOf 7) hv
      rw [degreeOf_mul_eq hu0 hv0, degreeOf_one] at this
      omega
    have hdegR : R.degreeOf 7 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp h7
    have hdegh : pderiv 7 (κ h) ≠ 0 := by
      intro e
      have := degreeOf_eq_zero_of_pderiv e
      rw [hRk, degreeOf_mul_eq hh0 hu0, this, hdegu] at hdegR
      exact hdegR rfl
    have hg0 : ∀ t₀ t₁ t₂ t₇, basisForm (evalP R) t₀ t₁ t₂ t₇ = 0 := by
      intro t₀ t₁ t₂ t₇
      obtain ⟨r, hr⟩ := hbasis t₀ t₁ t₂ t₇
      rw [← rename_basisForm] at hr
      have := congrArg κ hr
      rw [hκ, killCompl_rename_app, map_mul] at this
      exact eq_zero_of_dvd_of_pderiv hdegh (pderiv_basisForm _ _ _ _ _) ⟨_, this⟩
    have h0 : (0 : MvPolynomial (Fin 11) K) ∣ rename (upperCoord i) R := by
      rw [rename_eq_upPsi hR]
      refine dvd_upPsi_of_basis i (fun t₀ t₁ t₂ t₇ ↦ ?_) _ _ _ _
      rw [← rename_basisForm, hg0, map_zero]
    have := zero_dvd_iff.mp h0
    exact hR0 (rename_injective _ (upperCoord_injective i) (this.trans (map_zero _).symm))

end Free

/-! ## Case: the factor involves a private variable -/

section Involves

variable {R : MvPolynomial (Fin 8) K} {i : Fin 4} {p : Fin 3 → Fin 11} {m : Fin 3 → Fin 8}

theorem lowerFace_seven (z : Fin 11 → K) (ℓ : Fin 4) : (initialOfCoords z).lowerFace ℓ 7 = 0 := by
  fin_cases ℓ <;> rfl

/-- The upper face `i` of `z`: raw entries and the three solved values. -/
noncomputable def upV (R : MvPolynomial (Fin 8) K) (i : Fin 4) (z : Fin 11 → K) : Fin 8 → K :=
  ![z (rawIdx i 0), z (rawIdx i 1), z (rawIdx i 2), z (rawIdx i 3),
    solve (evalP R) ((initialOfCoords z).lowerFace (upperLow i 0)),
    solve (evalP R) ((initialOfCoords z).lowerFace (upperLow i 1)),
    solve (evalP R) ((initialOfCoords z).lowerFace (upperLow i 2)), 0]

theorem lowerFace_update_own (hd : PrivData i p m) (k : Fin 3) (z : Fin 11 → K) (s : K) :
    (initialOfCoords (update z (p k) s)).lowerFace (upperLow i k) =
      update ((initialOfCoords z).lowerFace (upperLow i k)) (m k) s := by
  funext j
  by_cases hj : j = 7
  · subst hj
    rw [lowerFace_seven, update_of_ne (hd.m7 k).symm, lowerFace_seven]
  rw [lowerFace_apply _ _ hj]
  by_cases hjm : j = m k
  · subst hjm
    rw [update_self, hd.pm k, update_self]
  · rw [update_of_ne hjm, lowerFace_apply _ _ hj, update_of_ne]
    intro e
    exact hjm (lowerCoord_injective _ (e.trans (hd.pm k).symm))

theorem lowerFace_update_other (hd : PrivData i p m) {k k' : Fin 3} (hk : k' ≠ k)
    (z : Fin 11 → K) (s : K) :
    (initialOfCoords (update z (p k) s)).lowerFace (upperLow i k') =
      (initialOfCoords z).lowerFace (upperLow i k') := by
  funext j
  by_cases hj : j = 7
  · subst hj; rw [lowerFace_seven, lowerFace_seven]
  rw [lowerFace_apply _ _ hj, lowerFace_apply _ _ hj, update_of_ne (hd.priv k k' hk j hj)]

theorem upV_update (hd : PrivData i p m) (k : Fin 3) (z : Fin 11 → K) (s : K) :
    upV R i (update z (p k) s) = update (upV R i z) (pslot k)
      (solve (evalP R) ((initialOfCoords (update z (p k) s)).lowerFace (upperLow i k))) := by
  funext j
  fin_cases k <;> fin_cases j <;>
    simp [upV, pslot, update_of_ne (hd.raw 0 0) s z, update_of_ne (hd.raw 0 1) s z, update_of_ne (hd.raw 0 2) s z, update_of_ne (hd.raw 0 3) s z, update_of_ne (hd.raw 1 0) s z, update_of_ne (hd.raw 1 1) s z, update_of_ne (hd.raw 1 2) s z, update_of_ne (hd.raw 1 3) s z, update_of_ne (hd.raw 2 0) s z, update_of_ne (hd.raw 2 1) s z, update_of_ne (hd.raw 2 2) s z, update_of_ne (hd.raw 2 3) s z,
      lowerFace_update_other hd (k := 0) (k' := 1) (by decide),
      lowerFace_update_other hd (k := 0) (k' := 2) (by decide),
      lowerFace_update_other hd (k := 1) (k' := 0) (by decide),
      lowerFace_update_other hd (k := 1) (k' := 2) (by decide),
      lowerFace_update_other hd (k := 2) (k' := 0) (by decide),
      lowerFace_update_other hd (k := 2) (k' := 1) (by decide)]

/-- **Sweep**: a polynomial ignoring slot `7` that vanishes on the upper faces of a nonempty
open set of data, on which the lower cubes are regular and the private split determinants are
nonzero, is zero. -/
theorem eq_zero_of_upV [Infinite K] (hR : PolyMA R) (hd : PrivData i p m)
    {S : MvPolynomial (Fin 8) K} (hS7 : (7 : Fin 8) ∉ S.vars) {H : MvPolynomial (Fin 11) K}
    (hH : H ≠ 0)
    (hgood : ∀ z, eval z H ≠ 0 → ∀ k, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow i k))
      ≠ 0 ∧ eval ((initialOfCoords z).lowerFace (upperLow i k)) (splitDet R (m k)) ≠ 0)
    (h : ∀ z, eval z H ≠ 0 → eval (upV R i z) S = 0) : S = 0 := by
  have step1 := stage hR (hd.m7 0) (V := upV R i) (H := H) (k := p 0) (p := 4)
    (F := fun z ↦ (initialOfCoords z).lowerFace (upperLow i 0)) (lowerFace_update_own hd 0)
    (upV_update hd 0) (fun z hz ↦ hgood z hz 0) h
  have step2 : ∀ a, ∀ z, eval z H ≠ 0 → ∀ b,
      eval (update (update (upV R i z) 4 a) 5 b) S = 0 := fun a ↦
    stage hR (hd.m7 1) (V := fun z ↦ update (upV R i z) 4 a) (H := H) (k := p 1) (p := 5)
      (F := fun z ↦ (initialOfCoords z).lowerFace (upperLow i 1)) (lowerFace_update_own hd 1)
      (fun z s ↦ by
        rw [upV_update hd 1, show pslot 1 = 5 from rfl,
          update_comm (by decide : (5 : Fin 8) ≠ 4)])
      (fun z hz ↦ hgood z hz 1) fun z hz ↦ step1 z hz a
  have step3 : ∀ a b, ∀ z, eval z H ≠ 0 → ∀ c,
      eval (update (update (update (upV R i z) 4 a) 5 b) 6 c) S = 0 := fun a b ↦
    stage hR (hd.m7 2) (V := fun z ↦ update (update (upV R i z) 4 a) 5 b) (H := H) (k := p 2)
      (p := 6) (F := fun z ↦ (initialOfCoords z).lowerFace (upperLow i 2))
      (lowerFace_update_own hd 2)
      (fun z s ↦ by
        rw [upV_update hd 2, show pslot 2 = 6 from rfl, update_comm (by decide : (6 : Fin 8) ≠ 4),
          update_comm (by decide : (6 : Fin 8) ≠ 5)])
      (fun z hz ↦ hgood z hz 2) fun z hz ↦ step2 a z hz b
  obtain ⟨u0, u1, u2, u3⟩ := upperCoord_raw i
  refine eq_zero_of_forall_eval_comp hH {0, 1, 2, 3} (upperCoord_injective i)
    fun z hz q hq ↦ ?_
  rw [← step3 (q 4) (q 5) z hz (q 6)]
  refine evalP_congr_vars (P := S) fun v hv ↦ ?_
  have hv7 : v ≠ 7 := fun e ↦ hS7 (e ▸ hv)
  fin_cases v
  · simp [upV, hq 0 (by simp), u0]
  · simp [upV, hq 1 (by simp), u1]
  · simp [upV, hq 2 (by simp), u2]
  · simp [upV, hq 3 (by simp), u3]
  · simp
  · simp
  · simp
  · exact absurd rfl hv7

/-- The upper form at `z` with the pair of cube `k` set to `(v, 1)` and the last pair to `(w, 1)`:
`κ_k(z) · P(upper face with slot k ↦ v, slot 7 ↦ w)`. -/
theorem eval_upPsi_true [Infinite K] (hR : PolyMA R) (k : Fin 3) {z : Fin 11 → K}
    (hz : ∀ k', slope (evalP R) ((initialOfCoords z).lowerFace (upperLow i k')) ≠ 0) (v w : K) :
    eval z (upPsi (evalP R) i (update (trueN (evalP R) i) k (C v)) (update (trueD (evalP R) i) k 1)
      (C w) 1) =
      (∏ k', if k' = k then 1 else slope (evalP R) ((initialOfCoords z).lowerFace (upperLow i k')))
        * evalP R (update (update (upV R i z) (pslot k) v) 7 w) := by
  have hQ := multiAffine_evalP hR
  have hA : ∀ k', eval z (lowerA (evalP R) (upperLow i k')) =
      slope (evalP R) ((initialOfCoords z).lowerFace (upperLow i k')) := fun k' ↦
    eval_lowerA hQ z _
  have hB : ∀ k', -eval z (lowerB (evalP R) (upperLow i k')) =
      slope (evalP R) ((initialOfCoords z).lowerFace (upperLow i k')) *
        solve (evalP R) ((initialOfCoords z).lowerFace (upperLow i k')) := fun k' ↦ by
    rw [eval_lowerB hQ, solve, mul_div_cancel₀ _ (hz k')]
  rw [upPsi, eval_homog]
  rw [homog_scaled hQ (f := update (update (upV R i z) (pslot k) v) 7 w)]
  · congr 1
    fin_cases k <;> simp [Fin.prod_univ_eight, Fin.prod_univ_three, trueD, hA]
  · intro j
    fin_cases k <;> fin_cases j <;> simp [trueD, hA, hz]
  · intro j
    fin_cases k <;> fin_cases j <;> simp [trueN, trueD, hA, hB, upV, pslot]

/-- **No factor involves a private variable**: if an irreducible `h` divides both cleared forms
of face `i` and involves the private variable of cube `k`, then `R` is not irreducible with
`X₄, …, X₇`. -/
theorem false_of_involves [CharZero K] (hirr : Irreducible R) (hR : PolyMA R)
    (h7 : (7 : Fin 8) ∈ R.vars) (hd : PrivData i p m) (hmR : ∀ k, m k ∈ R.vars)
    (hsR : ∀ k, pslot k ∈ R.vars) {h : MvPolynomial (Fin 11) K} (k : Fin 3)
    (hk : pderiv (p k) h ≠ 0) (hB : h ∣ upperB (evalP R) i) (hA : h ∣ upperA (evalP R) i) :
    False := by
  have hdeg : R.degreeOf 7 = 1 := by
    have := hR 7
    have := mem_vars_iff_degreeOf_ne_zero.mp h7
    omega
  obtain ⟨n₀, n₁, d₀, d₁, hn, hdd, f0, f1, f2, f3, hdet⟩ :=
    pair_split hR (upperLow i k) (hd.m7 k)
  rw [hd.pm k] at hn hdd f0 f1 f2 f3
  set N := trueN (evalP R) i
  set Dn := trueD (evalP R) i
  set Φ : MvPolynomial (Fin 11) K → MvPolynomial (Fin 11) K → MvPolynomial (Fin 11) K →
      MvPolynomial (Fin 11) K → MvPolynomial (Fin 11) K :=
    fun x y c e ↦ upPsi (evalP R) i (update N k x) (update Dn k y) c e with hΦ
  have hfreeΦ : ∀ x y c e : MvPolynomial (Fin 11) K, pderiv (p k) x = 0 → pderiv (p k) y = 0 →
      pderiv (p k) c = 0 → pderiv (p k) e = 0 → pderiv (p k) (Φ x y c e) = 0 := by
    intro x y c e hx hy hc he
    refine pderiv_upPsi_eq_zero (fun j ↦ hd.raw k j) (fun k' ↦ ?_) (fun k' ↦ ?_) hc he
    · by_cases h' : k' = k
      · subst h'; simpa using hx
      · rw [update_of_ne h']; exact (pderiv_true_eq_zero hd h').1
    · by_cases h' : k' = k
      · subst h'; simpa using hy
      · rw [update_of_ne h']; exact (pderiv_true_eq_zero hd h').2
  -- The cleared forms are affine in `X_{p k}`.
  have hUB : upperB (evalP R) i = N k * Φ 1 0 0 1 + Dn k * Φ 0 1 0 1 := by
    have := upPsi_pair (Q := evalP R) i N Dn 0 1 k (N k) (Dn k)
    rw [update_eq_self, update_eq_self] at this
    rw [upperB_eq_upPsi]
    exact this
  have hUA : upperA (evalP R) i = N k * Φ 1 0 1 0 + Dn k * Φ 0 1 1 0 := by
    have := upPsi_pair (Q := evalP R) i N Dn 1 0 k (N k) (Dn k)
    rw [update_eq_self, update_eq_self] at this
    rw [upperA_eq_upPsi]
    exact this
  have hNk : N k = n₀ + n₁ * X (p k) := hn
  have hDk : Dn k = d₀ + d₁ * X (p k) := hdd
  set b0 := n₀ * Φ 1 0 0 1 + d₀ * Φ 0 1 0 1
  set b1 := n₁ * Φ 1 0 0 1 + d₁ * Φ 0 1 0 1
  set a0 := n₀ * Φ 1 0 1 0 + d₀ * Φ 0 1 1 0
  set a1 := n₁ * Φ 1 0 1 0 + d₁ * Φ 0 1 1 0
  have hE : h ∣ a1 * b0 - b1 * a0 := by
    have e : a1 * b0 - b1 * a0 = a1 * upperB (evalP R) i - b1 * upperA (evalP R) i := by
      rw [hUB, hUA, hNk, hDk]; ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_right hA _)
  have hfree : ∀ x y c e : MvPolynomial (Fin 11) K, x ∈ ({0, 1} : Set _) → y ∈ ({0, 1} : Set _) →
      c ∈ ({0, 1} : Set _) → e ∈ ({0, 1} : Set _) → pderiv (p k) (Φ x y c e) = 0 := by
    intro x y c e hx hy hc he
    have h01 : ∀ u : MvPolynomial (Fin 11) K, u ∈ ({0, 1} : Set _) → pderiv (p k) u = 0 := by
      intro u hu
      rcases hu with rfl | rfl <;> simp
    exact hfreeΦ x y c e (h01 x hx) (h01 y hy) (h01 c hc) (h01 e he)
  have hE0 : a1 * b0 - b1 * a0 = 0 := by
    refine eq_zero_of_dvd_of_pderiv hk ?_ hE
    simp only [b0, b1, a0, a1, map_sub, map_add, Derivation.leibniz, smul_eq_mul, f0, f1, f2, f3,
      hfree 1 0 0 1 (by simp) (by simp) (by simp) (by simp),
      hfree 0 1 0 1 (by simp) (by simp) (by simp) (by simp),
      hfree 1 0 1 0 (by simp) (by simp) (by simp) (by simp),
      hfree 0 1 1 0 (by simp) (by simp) (by simp) (by simp)]
    ring
  -- Hence the split determinant of the pencil slot vanishes on the upper faces.
  set Δ := Φ 1 0 0 1 * Φ 0 1 1 0 - Φ 0 1 0 1 * Φ 1 0 1 0 with hΔ
  have hDne : rename (lowerCoord (upperLow i k)) (splitDet R (m k)) ≠ 0 :=
    (rename_ne_zero_of_injective (lowerCoord_injective _))
      (splitDet_ne_zero hirr hR hdeg (hd.m7 k) (hmR k))
  have hΔ0 : Δ = 0 := by
    have e : a1 * b0 - b1 * a0 = (n₀ * d₁ - n₁ * d₀) * Δ := by
      simp only [a1, b0, b1, a0, hΔ]; ring
    rw [e, hdet] at hE0
    exact (mul_eq_zero.mp hE0).resolve_left hDne
  -- Evaluate `Δ`.
  have hQ := multiAffine_evalP hR
  have hs7 : pslot k ≠ 7 := by fin_cases k <;> decide
  obtain ⟨H, hH_def⟩ : ∃ H, H = (∏ ℓ, lowerA (evalP R) ℓ) *
      ∏ k', rename (lowerCoord (upperLow i k')) (splitDet R (m k')) := ⟨_, rfl⟩
  have hH : H ≠ 0 := by
    rw [hH_def]
    refine mul_ne_zero (prod_lowerA_ne_zero hR h7) (Finset.prod_ne_zero_iff.mpr fun k' _ ↦ ?_)
    exact rename_ne_zero_of_injective (lowerCoord_injective _)
      (splitDet_ne_zero hirr hR hdeg (hd.m7 k') (hmR k'))
  have hgood : ∀ z, eval z H ≠ 0 → ∀ k', slope (evalP R)
      ((initialOfCoords z).lowerFace (upperLow i k')) ≠ 0 ∧
      eval ((initialOfCoords z).lowerFace (upperLow i k')) (splitDet R (m k')) ≠ 0 := by
    intro z hz k'
    rw [hH_def, map_mul, map_prod, map_prod] at hz
    have h1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hz) (upperLow i k')
      (Finset.mem_univ _)
    have h2 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) k' (Finset.mem_univ _)
    rw [eval_lowerA hQ] at h1
    rw [eval_rename_lowerCoord seven_not_mem_vars_splitDet] at h2
    exact ⟨h1, h2⟩
  refine splitDet_ne_zero hirr hR hdeg hs7 (hsR k) (eq_zero_of_upV hR hd
    seven_not_mem_vars_splitDet hH hgood fun z hz ↦ ?_)
  have hz := fun k' ↦ (hgood z hz k').1
  set κ := ∏ k', if k' = k then 1 else slope (evalP R)
    ((initialOfCoords z).lowerFace (upperLow i k')) with hκ
  have hκ0 : κ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k' _ ↦ by
    split_ifs
    · exact one_ne_zero
    · exact hz k'
  set V := upV R i z
  have E := fun v w ↦ eval_upPsi_true (i := i) hR k hz v w
  -- The four values of `Φ` in terms of `E`.
  have p11 : ∀ c e, Φ 1 1 c e = Φ 1 0 c e + Φ 0 1 c e := fun c e ↦ by
    simp only [hΦ]; rw [upPsi_pair]; ring
  have l11 : ∀ x y, Φ x y 1 1 = Φ x y 1 0 + Φ x y 0 1 := fun x y ↦ by
    simp only [hΦ]; rw [upPsi_last]; ring
  have eΦ : ∀ v w : K, eval z (Φ (C v) 1 (C w) 1) =
      κ * evalP R (update (update V (pslot k) v) 7 w) := E
  have e00 := eΦ 0 0
  have e10 := eΦ 1 0
  have e01 := eΦ 0 1
  have e11 := eΦ 1 1
  simp only [C_0, C_1] at e00 e10 e01 e11
  have hB0 := const_update_split hR hs7 V 0
  have hB1 := const_update_split hR hs7 V 1
  have hA0 := slope_update_split hR hs7 V 0
  have hA1 := slope_update_split hR hs7 V 1
  simp only [slope] at hA0 hA1
  have hΔz := congrArg (MvPolynomial.eval z) hΔ0
  rw [hΔ, map_zero, map_sub, map_mul, map_mul] at hΔz
  have q1 := congrArg (MvPolynomial.eval z) (p11 0 1)
  have q2 := congrArg (MvPolynomial.eval z) (l11 0 1)
  have q3 := congrArg (MvPolynomial.eval z) (l11 1 1)
  have q4 := congrArg (MvPolynomial.eval z) (p11 1 0)
  have q5 := congrArg (MvPolynomial.eval z) (p11 1 1)
  simp only [map_add] at q1 q2 q3 q4 q5
  have v1 : MvPolynomial.eval z (Φ 0 1 0 1) =
      κ * MvPolynomial.eval V (splitB₀ R (pslot k)) := by
    rw [e00, hB0]; ring
  have v2 : MvPolynomial.eval z (Φ 1 0 0 1) =
      κ * MvPolynomial.eval V (splitB₁ R (pslot k)) := by
    linear_combination -q1 + e10 - e00 + κ * hB1 - κ * hB0
  have v3 : MvPolynomial.eval z (Φ 0 1 1 0) =
      κ * MvPolynomial.eval V (splitA₀ R (pslot k)) := by
    linear_combination -q2 + e01 - e00 + κ * hA0
  have v4 : MvPolynomial.eval z (Φ 1 0 1 0) =
      κ * MvPolynomial.eval V (splitA₁ R (pslot k)) := by
    linear_combination -q4 - q3 + e11 - e10 + κ * hA1 - v3
  rw [v1, v2, v3, v4] at hΔz
  have key : κ ^ 2 * MvPolynomial.eval V (splitDet R (pslot k)) = 0 := by
    simp only [splitDet, map_sub, map_mul]
    linear_combination hΔz
  exact (mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 hκ0)

end Involves

/-! ## Lemma F -/

section LemmaF

variable {R : MvPolynomial (Fin 8) K}

/-- The slot at which the `k`-th lower cube of upper face `i` reads its private variable. -/
def privSlot : Fin 4 → Fin 3 → Fin 8 := ![![6, 6, 6], ![5, 5, 6], ![4, 5, 5], ![4, 4, 4]]

/-- The private coordinate of the `k`-th lower cube of upper face `i`: the face variable `x_ab`
of that cube that no other entry of the upper face reads. -/
def privCoord : Fin 4 → Fin 3 → Fin 11 := ![![8, 9, 10], ![6, 7, 10], ![5, 7, 9], ![5, 6, 8]]

theorem privData (i : Fin 4) : PrivData i (privCoord i) (privSlot i) := by
  fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **Lemma F, two halves**: an irreducible common factor of the two cleared forms of an upper
face either involves no private variable and divides a private split determinant, or does not
exist. -/
theorem lemmaF_aux [CharZero K] (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (h7 : (7 : Fin 8) ∈ R.vars) (i : Fin 4) {h : MvPolynomial (Fin 11) K} (hh : Irreducible h)
    (hB : h ∣ upperB (evalP R) i) (hA : h ∣ upperA (evalP R) i) :
    (∀ k, pderiv (privCoord i k) h = 0) ∧
      ∃ k : Fin 3, h ∣ rename (lowerCoord (upperLow i k)) (splitDet R (privSlot i k)) := by
  have hmR : ∀ k, privSlot i k ∈ R.vars := by
    intro k; fin_cases i <;> fin_cases k <;> assumption
  have hsR : ∀ k, pslot k ∈ R.vars := by
    intro k; fin_cases k <;> assumption
  have hfree : ∀ k, pderiv (privCoord i k) h = 0 := by
    intro k
    by_contra hk
    exact false_of_involves hirr hR h7 (privData i) hmR hsR k hk hB hA
  refine ⟨hfree, ?_⟩
  by_contra hcon
  push Not at hcon
  exact false_of_free hirr hR h7 (privData i) hh hfree hcon hB hA

/-- **Lemma F** (`o2-conjecture-E.md` R4): let `R` be irreducible and multiaffine, depending on
`X₄, X₅, X₆, X₇`, over a field of characteristic zero. Every irreducible common factor `h` of the
two cleared forms `UB_d`, `UA_d` of an upper cube `d` (i.e. every irreducible factor of the
eliminant `g_d = gcd(UB_d, UA_d)`) divides the private split determinant `D^{priv}_ℓ` of one of
the three lower cubes `ℓ ∋ d`. -/
theorem lemmaF [CharZero K] (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (h7 : (7 : Fin 8) ∈ R.vars) (i : Fin 4) {h : MvPolynomial (Fin 11) K} (hh : Irreducible h)
    (hB : h ∣ upperB (evalP R) i) (hA : h ∣ upperA (evalP R) i) :
    ∃ k : Fin 3, h ∣ rename (lowerCoord (upperLow i k)) (splitDet R (privSlot i k)) :=
  (lemmaF_aux hirr hR h4 h5 h6 h7 i hh hB hA).2

/-- **The eliminant is free of the private face variables** (`o2-conjecture-E.md` R4, degree
count): under the hypotheses of `lemmaF`, an irreducible common factor of `UB_d, UA_d` does not
involve the private variables `x_ab` (`a, b ≠ d`) of the upper cube `d`. -/
theorem lemmaF_free [CharZero K] (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars)
    (h7 : (7 : Fin 8) ∈ R.vars) (i : Fin 4) {h : MvPolynomial (Fin 11) K} (hh : Irreducible h)
    (hB : h ∣ upperB (evalP R) i) (hA : h ∣ upperA (evalP R) i) (k : Fin 3) :
    privCoord i k ∉ h.vars := by
  intro hv
  have := degreeOf_eq_zero_of_pderiv ((lemmaF_aux hirr hR h4 h5 h6 h7 i hh hB hA).1 k)
  exact mem_vars_iff_degreeOf_ne_zero.mp hv this

end LemmaF

end IntegrableSystems.CubeType.ConjE
