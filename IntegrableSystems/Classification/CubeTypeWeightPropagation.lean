module

public import IntegrableSystems.Classification.CubeTypeConjEFactor

/-!
# O2: weight propagation through the 4-cube (Theorems 10 and 10′)

Round 2 of `docs/conjectures/o2-split-determinant-factorization.md` (§R2.1, §R2.2, §R7).
For a multi-affine `R` write `Λ(R)` for its torus weights: `μ ∈ ℤ⁸` such that `∑ μᵢ mᵢ` is the
same number for every monomial `m` of `R` (`IsWeightOf`). The torus form of the same notion is
`IsTorusSymm R a`: `∏ aᵢ ^ mᵢ` is the same for every monomial, so `R(a · x) = c · R(x)`.

* `isTorusSymm_of_graph`: if the scaled polynomial `R(b · ·)` vanishes at the upper face of
  upper cube `k` completed by its top value, on a nonempty principal open set, then `b` is a
  torus symmetry of `R` (irreducible, multi-affine, with `X₄, …, X₇`). The proof clears
  denominators: `A·B' − A'·B` vanishes on the upper faces, hence identically (independence
  of the seven upper entries, the sweep of Lemma B), so `R ∣ R(b · ·)`, and the quotient is a
  constant because both have the same support.
* `torusSymm_propagation` (**Theorem 10, torus form**) and `weight_propagation`
  (**Theorem 10**, the statement of §R7): for an irreducible multi-affine GA `R` with
  `X₄, …, X₇` and a weight `w` on the 16 vertices of the 4-cube, `w` restricted to the four
  lower cubes and to one upper cube in `Λ(R)` gives `w` restricted to every upper cube in
  `Λ(R)` (characteristic `0` for the weight form).
* `weight_propagation_free` (**Theorem 10′**, one unconstrained lower cube `L`, `t_L = 1`):
  the lower cube `L` may be left unconstrained when, in every upper cube that contains its
  solved value, the slot `s` of that value has `e_s + e₇ ∈ Λ(R)`; the conclusion is drawn for
  upper cubes that, like the reference cube, contain the solved value of `L`.

Vertex indexing of the 4-cube: `0, …, 10` are the eleven initial values in the field order of
`initialOfCoords` (`x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄`), `11 + ℓ` the solved value
of lower cube `ℓ` (`123, 124, 134, 234`), and `15` the top.

Scope: the forward step only (four lower cubes and one upper cube give the other upper
cubes). The exchanged statement of the note (four upper cubes and one lower cube give the
other lower cubes) needs generic agreement of the reversed rule `R(X₇₋ᵢ)`, which is not
available in Lean. Theorem 10′ is formalized for one unconstrained lower cube with `t_L = 1`.
No classification statement by itself; not C3, not O2, no BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.WeightPropagation

open Function MvPolynomial ConjE

variable {K : Type*} [Field K]

/-! ## Torus symmetries and weights -/

/-- `a` is a torus symmetry of `R`: `∏ aᵢ ^ mᵢ` takes one value on the support of `R`. -/
def IsTorusSymm (R : MvPolynomial (Fin 8) K) (a : Fin 8 → K) : Prop :=
  ∃ c : K, ∀ m ∈ R.support, ∏ i, a i ^ m i = c

/-- `μ` is a torus weight of `R` (`μ ∈ Λ(R)`): `∑ μᵢ mᵢ` takes one value on the support. -/
def IsWeightOf (R : MvPolynomial (Fin 8) K) (μ : Fin 8 → ℤ) : Prop :=
  ∃ c : ℤ, ∀ m ∈ R.support, ∑ i, μ i * (m i : ℤ) = c

theorem eval_mul_of_prod_eq {R : MvPolynomial (Fin 8) K} {a : Fin 8 → K} {c : K}
    (h : ∀ m ∈ R.support, ∏ i, a i ^ m i = c) (x : Fin 8 → K) :
    eval (a * x) R = c * eval x R := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib, h m hm]
  ring

theorem prod_ne_zero_of_ne_zero {a : Fin 8 → K} (ha : ∀ i, a i ≠ 0) (m : Fin 8 →₀ ℕ) :
    ∏ i, a i ^ m i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (ha i)

/-- A torus symmetry scales the values: `R(a · x) = c · R(x)` with `c ≠ 0`. -/
theorem IsTorusSymm.exists_eval {R : MvPolynomial (Fin 8) K} {a : Fin 8 → K}
    (h : IsTorusSymm R a) (ha : ∀ i, a i ≠ 0) (hR : R ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ x, eval (a * x) R = c * eval x R := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨m, hm⟩ := support_nonempty.mpr hR
  exact ⟨c, hc m hm ▸ prod_ne_zero_of_ne_zero ha m, eval_mul_of_prod_eq hc⟩

theorem IsTorusSymm.mul {R : MvPolynomial (Fin 8) K} {a b : Fin 8 → K} (ha : IsTorusSymm R a)
    (hb : IsTorusSymm R b) : IsTorusSymm R (a * b) := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  exact ⟨c * d, fun m hm ↦ by
    simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib, hc m hm, hd m hm]⟩

theorem isTorusSymm_one (R : MvPolynomial (Fin 8) K) : IsTorusSymm R 1 :=
  ⟨1, fun m _ ↦ by simp⟩

/-! ## The scaled polynomial `R(a · X)` -/

section Scale

variable {σ : Type*} [Fintype σ]

/-- The polynomial `R(a · X)`, written on the support of `R`. -/
noncomputable def scalePoly (a : σ → K) (R : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ m ∈ R.support, monomial m (R.coeff m * ∏ i, a i ^ m i)

theorem coeff_scalePoly (a : σ → K) (R : MvPolynomial σ K) (n : σ →₀ ℕ) :
    (scalePoly a R).coeff n = R.coeff n * ∏ i, a i ^ n i := by
  classical
  rw [scalePoly, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' R.support n]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, zero_mul]

theorem eval_scalePoly (a : σ → K) (R : MvPolynomial σ K) (x : σ → K) :
    eval x (scalePoly a R) = eval (a * x) R := by
  rw [scalePoly, map_sum, eval_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _)]
  simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]
  ring

theorem support_scalePoly {a : σ → K} (ha : ∀ i, a i ≠ 0) (R : MvPolynomial σ K) :
    (scalePoly a R).support = R.support := by
  ext n
  rw [mem_support_iff, mem_support_iff, coeff_scalePoly]
  exact ⟨fun h ↦ left_ne_zero_of_mul h, fun h ↦ mul_ne_zero h
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (ha i))⟩

theorem scalePoly_ne_zero {a : σ → K} (ha : ∀ i, a i ≠ 0) {R : MvPolynomial σ K} (hR : R ≠ 0) :
    scalePoly a R ≠ 0 := by
  intro h0
  apply hR
  rw [← support_eq_empty, ← support_scalePoly ha, h0, MvPolynomial.support_zero]

theorem totalDegree_scalePoly {a : σ → K} (ha : ∀ i, a i ≠ 0) (R : MvPolynomial σ K) :
    (scalePoly a R).totalDegree = R.totalDegree := by
  rw [totalDegree, totalDegree, support_scalePoly ha]

end Scale

theorem polyMA_scalePoly {a : Fin 8 → K} (ha : ∀ i, a i ≠ 0) {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) : PolyMA (scalePoly a R) := by
  intro v
  rw [degreeOf_eq_sup, support_scalePoly ha, ← degreeOf_eq_sup]
  exact hR v

/-- **From the cleared identity to a torus symmetry.** If `A · R(a·X) = A' · R` with `A`, `A'`
the slope polynomials of `R`, `R(a·X)`, then `a` is a torus symmetry of the irreducible `R`. -/
theorem isTorusSymm_of_mul_eq {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hR : PolyMA R)
    (h7 : (7 : Fin 8) ∈ R.vars) {a : Fin 8 → K} (ha : ∀ i, a i ≠ 0)
    (h : slopePoly R * scalePoly a R = slopePoly (scalePoly a R) * R) : IsTorusSymm R a := by
  have hprime : Prime R := hirr.prime
  have hR0 : R ≠ 0 := hirr.ne_zero
  have hdvd : R ∣ slopePoly R * scalePoly a R := ⟨slopePoly (scalePoly a R), by rw [h, mul_comm]⟩
  rcases hprime.dvd_or_dvd hdvd with hA | hS
  · exfalso
    obtain ⟨q, hq⟩ := hA
    have hA0 := slopePoly_ne_zero_of_mem hR h7
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hA0 hq
    have h7A : (7 : Fin 8) ∉ (slopePoly R).vars := fun hv ↦ by
      simpa using vars_slopePoly_subset R hv
    have := congrArg (degreeOf 7) hq
    rw [degreeOf_mul_eq hR0 hq0, not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr h7A)] at this
    have := mem_vars_iff_degreeOf_ne_zero.mp h7
    omega
  · obtain ⟨q, hq⟩ := hS
    have hS0 : scalePoly a R ≠ 0 := scalePoly_ne_zero ha hR0
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hS0 hq
    have hdeg := congrArg totalDegree hq
    rw [totalDegree_scalePoly ha, totalDegree_mul_of_isDomain hR0 hq0] at hdeg
    have hq' : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
    refine ⟨q.coeff 0, fun m hm ↦ ?_⟩
    have e := congrArg (fun p : MvPolynomial (Fin 8) K ↦ p.coeff m) hq
    rw [coeff_scalePoly, hq', mul_comm R, coeff_C_mul, mul_comm (q.coeff 0)] at e
    exact mul_left_cancel₀ (mem_support_iff.mp hm) e

/-! ## Independence of the seven upper entries (the sweep of Lemma B) -/

/-- **The sweep, for any polynomial free of slot `7`.** The proof of
`ConjE.upperA_ne_zero_aux` with the slope polynomial replaced by any `S` whose values do not
depend on slot `7`, and the vanishing assumed on a principal open set `{G ≠ 0}`. -/
theorem eq_zero_of_upFace_aux [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h7 : (7 : Fin 8) ∈ R.vars) (i : Fin 4) (k₄ k₅ k₆ : Fin 11)
    (m₄ m₅ m₆ : Fin 8) (hm₄ : m₄ ≠ 7) (hm₅ : m₅ ≠ 7) (hm₆ : m₆ ≠ 7) (hm₄R : m₄ ∈ R.vars)
    (hm₅R : m₅ ∈ R.vars) (hm₆R : m₆ ∈ R.vars)
    (hF₄ : ∀ (z : Fin 11 → K) s, (initialOfCoords (update z k₄ s)).lowerFace (upperLow i 0) =
      update ((initialOfCoords z).lowerFace (upperLow i 0)) m₄ s)
    (hF₅ : ∀ (z : Fin 11 → K) s, (initialOfCoords (update z k₅ s)).lowerFace (upperLow i 1) =
      update ((initialOfCoords z).lowerFace (upperLow i 1)) m₅ s)
    (hF₆ : ∀ (z : Fin 11 → K) s, (initialOfCoords (update z k₆ s)).lowerFace (upperLow i 2) =
      update ((initialOfCoords z).lowerFace (upperLow i 2)) m₆ s)
    (hV₄ : ∀ (z : Fin 11 → K) s, upFace R i (update z k₄ s) = update (upFace R i z) 4
      (solve (evalP R) ((initialOfCoords (update z k₄ s)).lowerFace (upperLow i 0))))
    (hV₅ : ∀ (z : Fin 11 → K) s, upFace R i (update z k₅ s) = update (upFace R i z) 5
      (solve (evalP R) ((initialOfCoords (update z k₅ s)).lowerFace (upperLow i 1))))
    (hV₆ : ∀ (z : Fin 11 → K) s, upFace R i (update z k₆ s) = update (upFace R i z) 6
      (solve (evalP R) ((initialOfCoords (update z k₆ s)).lowerFace (upperLow i 2))))
    (hraw : ∀ (z : Fin 11 → K) (j : Fin 8), j ∈ ({0, 1, 2, 3} : Finset (Fin 8)) →
      upFace R i z j = z (upperCoord i j))
    {S : MvPolynomial (Fin 8) K}
    (hS7 : ∀ f g : Fin 8 → K, (∀ v, v ≠ 7 → f v = g v) → eval f S = eval g S)
    {G : MvPolynomial (Fin 11) K} (hG : G ≠ 0)
    (h : ∀ z, MvPolynomial.eval z G ≠ 0 → eval (upFace R i z) S = 0) : S = 0 := by
  have hdeg : R.degreeOf 7 = 1 := by
    have := hR 7
    have := mem_vars_iff_degreeOf_ne_zero.mp h7
    omega
  have hD : ∀ m, m ≠ 7 → m ∈ R.vars → splitDet R m ≠ 0 := fun m hm hmR ↦
    splitDet_ne_zero hirr hR hdeg hm hmR
  have hQ := multiAffine_evalP hR
  obtain ⟨H, hH_def⟩ : ∃ H, H = G * ((∏ ℓ, lowerA (evalP R) ℓ) *
      rename (lowerCoord (upperLow i 0)) (splitDet R m₄) *
      rename (lowerCoord (upperLow i 1)) (splitDet R m₅) *
      rename (lowerCoord (upperLow i 2)) (splitDet R m₆)) := ⟨_, rfl⟩
  have hH : H ≠ 0 := by
    rw [hH_def]
    refine mul_ne_zero hG (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (prod_lowerA_ne_zero hR h7) ?_) ?_) ?_)
    · exact rename_ne_zero_of_injective (lowerCoord_injective _) (hD _ hm₄ hm₄R)
    · exact rename_ne_zero_of_injective (lowerCoord_injective _) (hD _ hm₅ hm₅R)
    · exact rename_ne_zero_of_injective (lowerCoord_injective _) (hD _ hm₆ hm₆R)
  have hgood : ∀ z, MvPolynomial.eval z H ≠ 0 →
      MvPolynomial.eval z G ≠ 0 ∧
      (∀ ℓ, slope (evalP R) ((initialOfCoords z).lowerFace ℓ) ≠ 0) ∧
      eval ((initialOfCoords z).lowerFace (upperLow i 0)) (splitDet R m₄) ≠ 0 ∧
      eval ((initialOfCoords z).lowerFace (upperLow i 1)) (splitDet R m₅) ≠ 0 ∧
      eval ((initialOfCoords z).lowerFace (upperLow i 2)) (splitDet R m₆) ≠ 0 := by
    intro z hz
    rw [hH_def, map_mul] at hz
    have hG' := left_ne_zero_of_mul hz
    have hz0 := right_ne_zero_of_mul hz
    rw [map_mul, map_mul, map_mul] at hz0
    have h6 := right_ne_zero_of_mul hz0
    have hz1 := left_ne_zero_of_mul hz0
    have h5 := right_ne_zero_of_mul hz1
    have hz2 := left_ne_zero_of_mul hz1
    have h4 := right_ne_zero_of_mul hz2
    have hl := left_ne_zero_of_mul hz2
    rw [eval_rename_lowerCoord seven_not_mem_vars_splitDet] at h4 h5 h6
    rw [map_prod] at hl
    refine ⟨hG', fun ℓ ↦ ?_, h4, h5, h6⟩
    rw [← eval_lowerA hQ]
    exact (Finset.prod_ne_zero_iff.mp hl) ℓ (Finset.mem_univ _)
  have step0 : ∀ z, MvPolynomial.eval z H ≠ 0 → eval (upFace R i z) S = 0 :=
    fun z hz ↦ h z (hgood z hz).1
  have step1 := stage hR hm₄ (V := upFace R i)
    (F := fun z ↦ (initialOfCoords z).lowerFace (upperLow i 0)) (p := 4) hF₄ hV₄
    (fun z hz ↦ ⟨(hgood z hz).2.1 _, (hgood z hz).2.2.1⟩) step0
  have step2 : ∀ a, ∀ z, MvPolynomial.eval z H ≠ 0 → ∀ b,
      eval (update (update (upFace R i z) 4 a) 5 b) S = 0 := fun a ↦
    stage hR hm₅ (V := fun z ↦ update (upFace R i z) 4 a)
      (F := fun z ↦ (initialOfCoords z).lowerFace (upperLow i 1)) (p := 5) hF₅
      (fun z s ↦ by rw [hV₅, update_comm (by decide : (5 : Fin 8) ≠ 4)])
      (fun z hz ↦ ⟨(hgood z hz).2.1 _, (hgood z hz).2.2.2.1⟩) fun z hz ↦ step1 z hz a
  have step3 : ∀ a b, ∀ z, MvPolynomial.eval z H ≠ 0 → ∀ c,
      eval (update (update (update (upFace R i z) 4 a) 5 b) 6 c) S = 0 :=
    fun a b ↦ stage hR hm₆ (V := fun z ↦ update (update (upFace R i z) 4 a) 5 b)
      (F := fun z ↦ (initialOfCoords z).lowerFace (upperLow i 2)) (p := 6) hF₆
      (fun z s ↦ by
        rw [hV₆, update_comm (by decide : (6 : Fin 8) ≠ 4),
          update_comm (by decide : (6 : Fin 8) ≠ 5)])
      (fun z hz ↦ ⟨(hgood z hz).2.1 _, (hgood z hz).2.2.2.2⟩) fun z hz ↦ step2 a z hz b
  refine eq_zero_of_forall_eval_comp hH {0, 1, 2, 3} (upperCoord_injective i)
    fun z hz p hp ↦ ?_
  rw [← step3 (p 4) (p 5) z hz (p 6)]
  refine hS7 _ _ fun v hv ↦ ?_
  by_cases e4 : v = 4
  · subst e4
    rw [update_of_ne (by decide), update_of_ne (by decide), update_self]
  by_cases e5 : v = 5
  · subst e5
    rw [update_of_ne (by decide), update_self]
  by_cases e6 : v = 6
  · subst e6
    rw [update_self]
  have hv' : v ∈ ({0, 1, 2, 3} : Finset (Fin 8)) := by
    revert hv e4 e5 e6; revert v; decide
  rw [update_of_ne e6, update_of_ne e5, update_of_ne e4, hraw z v hv', hp v hv']

/-- Coordinate bookkeeping for `eq_zero_of_upFace_aux` (as in `ConjE.upperA_ne_zero`). -/
local macro "wp_book" : tactic => `(tactic| first
  | (intro z s; funext j; fin_cases j <;>
      simp [upFace, Initial.lowerFace, Initial.upperFace, upperLow, Initial.faceUpper₁,
        Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
        Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords])
  | (intro z j hj
     revert hj
     fin_cases j <;>
      simp [upFace, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂,
        Initial.faceUpper₃, Initial.faceUpper₄, face, initialOfCoords, upperCoord]))

/-- **Independence of the upper entries**: for an irreducible multi-affine `R` with
`X₄, …, X₇`, a polynomial `S` whose values ignore slot `7` and that vanishes at the upper face
`i` of every point of a nonempty principal open set is zero. -/
theorem eq_zero_of_upFace [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars)
    (h6 : (6 : Fin 8) ∈ R.vars) (h7 : (7 : Fin 8) ∈ R.vars) (i : Fin 4)
    {S : MvPolynomial (Fin 8) K}
    (hS7 : ∀ f g : Fin 8 → K, (∀ v, v ≠ 7 → f v = g v) → eval f S = eval g S)
    {G : MvPolynomial (Fin 11) K} (hG : G ≠ 0)
    (h : ∀ z, MvPolynomial.eval z G ≠ 0 → eval (upFace R i z) S = 0) : S = 0 := by
  fin_cases i
  · exact eq_zero_of_upFace_aux hirr hR h7 0 8 9 10 6 6 6 (by decide) (by decide) (by decide)
      h6 h6 h6 (by wp_book) (by wp_book) (by wp_book) (by wp_book) (by wp_book)
      (by wp_book) (by wp_book) hS7 hG h
  · exact eq_zero_of_upFace_aux hirr hR h7 1 6 7 10 5 5 6 (by decide) (by decide) (by decide)
      h5 h5 h6 (by wp_book) (by wp_book) (by wp_book) (by wp_book) (by wp_book)
      (by wp_book) (by wp_book) hS7 hG h
  · exact eq_zero_of_upFace_aux hirr hR h7 2 5 7 9 4 5 5 (by decide) (by decide) (by decide)
      h4 h5 h5 (by wp_book) (by wp_book) (by wp_book) (by wp_book) (by wp_book)
      (by wp_book) (by wp_book) hS7 hG h
  · exact eq_zero_of_upFace_aux hirr hR h7 3 5 6 8 4 4 4 (by decide) (by decide) (by decide)
      h4 h4 h4 (by wp_book) (by wp_book) (by wp_book) (by wp_book) (by wp_book)
      (by wp_book) (by wp_book) hS7 hG h

/-! ## The graph lemma -/

/-- The top value computed through upper cube `k`. -/
noncomputable abbrev topVal (R : MvPolynomial (Fin 8) K) (k : Fin 4) (z : Fin 11 → K) : K :=
  solve (evalP R) (upFace R k z)

/-- **The graph lemma.** Let `R` be irreducible, multi-affine, with `X₄, …, X₇`. If `R(b · ·)`
vanishes at the upper face `k` completed by its top value, for every point of a nonempty
principal open set, then `b` is a torus symmetry of `R`. -/
theorem isTorusSymm_of_graph [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars)
    (h6 : (6 : Fin 8) ∈ R.vars) (h7 : (7 : Fin 8) ∈ R.vars) (k : Fin 4) {b : Fin 8 → K}
    (hb : ∀ i, b i ≠ 0) {G : MvPolynomial (Fin 11) K} (hG : G ≠ 0)
    (h : ∀ z, MvPolynomial.eval z G ≠ 0 →
      eval (b * update (upFace R k z) 7 (topVal R k z)) R = 0) :
    IsTorusSymm R b := by
  set S := scalePoly b R with hSdef
  have hS : PolyMA S := polyMA_scalePoly hb hR
  have hQ := multiAffine_evalP hR
  have hQS := multiAffine_evalP hS
  have hΔ0 : slopePoly R * constPoly S - slopePoly S * constPoly R = 0 := by
    refine eq_zero_of_upFace hirr hR h4 h5 h6 h7 k ?_
      (mul_ne_zero hG (regPoly_ne_zero hirr hR h4 h5 h6 h7)) ?_
    · intro f g hfg
      simp only [map_sub, map_mul]
      rw [eval_slopePoly_congr' (R := R) hfg, eval_constPoly_congr (R := R) hfg,
        eval_slopePoly_congr' (R := S) hfg, eval_constPoly_congr (R := S) hfg]
    · intro z hz
      rw [map_mul] at hz
      have hGz := left_ne_zero_of_mul hz
      have hr := (eightSlopeRegular_iff _).mp
        ((eval_regPoly_ne_zero_iff hQ z).mp (right_ne_zero_of_mul hz))
      have hA : slope (evalP R) (upFace R k z) ≠ 0 := hr.2 k
      have e : evalP S (update (upFace R k z) 7 (topVal R k z)) = 0 := by
        rw [evalP, hSdef, eval_scalePoly]
        exact h z hGz
      rw [hQS] at e
      have hT : topVal R k z * slope (evalP R) (upFace R k z) +
          evalP R (update (upFace R k z) 7 0) = 0 := by
        rw [topVal, solve, div_mul_cancel₀ _ hA]
        ring
      simp only [map_sub, map_mul, eval_slopePoly, eval_constPoly]
      unfold slope at hT hA ⊢
      linear_combination (evalP R (update (upFace R k z) 7 1) -
        evalP R (update (upFace R k z) 7 0)) * e -
        (evalP S (update (upFace R k z) 7 1) - evalP S (update (upFace R k z) 7 0)) * hT
  have eR := eq_X_seven_mul_slopePoly_add hR
  have eS := eq_X_seven_mul_slopePoly_add hS
  refine isTorusSymm_of_mul_eq hirr hR h7 hb ?_
  linear_combination slopePoly R * eS - slopePoly S * eR + hΔ0

/-! ## The 4-cube: vertices and the torus action on initial data -/

/-- The eleven initial vertices among the 16 vertices of the 4-cube. -/
def ini : Fin 11 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- The vertices of lower cube `ℓ` (`123, 124, 134, 234`) in slot order; slot `7` is the
solved value `11 + ℓ`. -/
def lowerVertex : Fin 4 → Fin 8 → Fin 16 :=
  ![![0, 1, 2, 3, 5, 6, 8, 11], ![0, 1, 2, 4, 5, 7, 9, 12], ![0, 1, 3, 4, 6, 7, 10, 13],
    ![0, 2, 3, 4, 8, 9, 10, 14]]

/-- The vertices of upper cube `k` (base `x_{k+1}`) in slot order; slot `7` is the top `15`. -/
def upperVertex : Fin 4 → Fin 8 → Fin 16 :=
  ![![1, 5, 6, 7, 11, 12, 13, 15], ![2, 5, 8, 9, 11, 12, 14, 15], ![3, 6, 8, 10, 11, 13, 14, 15],
    ![4, 7, 9, 10, 12, 13, 14, 15]]

theorem upperVertex_seven (k : Fin 4) : upperVertex k 7 = 15 := by
  fin_cases k <;> rfl

theorem upperVertex_injective (k : Fin 4) : Injective (upperVertex k) := by
  fin_cases k <;> decide

theorem lowerVertex_seven_injective : Injective fun ℓ : Fin 4 ↦ lowerVertex ℓ 7 := by
  decide

theorem upperVertex_ne_top {k : Fin 4} {j : Fin 8} {ℓ : Fin 4}
    (h : upperVertex k j = lowerVertex ℓ 7) : j ≠ 7 := by
  rintro rfl
  revert h
  fin_cases k <;> fin_cases ℓ <;> decide

theorem ini_ne_lowerVertex_seven (v : Fin 11) (ℓ : Fin 4) : ini v ≠ lowerVertex ℓ 7 := by
  revert v ℓ
  decide

/-- The torus action of `t` on the initial data. -/
def scaleZ (t : Fin 16 → K) (z : Fin 11 → K) : Fin 11 → K := (t ∘ ini) * z

theorem lowerFace_scaleZ (t : Fin 16 → K) (z : Fin 11 → K) (ℓ : Fin 4) :
    (initialOfCoords (scaleZ t z)).lowerFace ℓ =
      (t ∘ lowerVertex ℓ) * (initialOfCoords z).lowerFace ℓ := by
  funext j
  fin_cases ℓ <;> fin_cases j <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords, scaleZ, lowerVertex, ini]

/-- The upper face `k`: four raw entries and three solved lower values. -/
theorem upFace_eq (R : MvPolynomial (Fin 8) K) (k : Fin 4) (z : Fin 11 → K) :
    upFace R k z = ![z (upperCoord k 0), z (upperCoord k 1), z (upperCoord k 2),
      z (upperCoord k 3), solve (evalP R) ((initialOfCoords z).lowerFace (upperLow k 0)),
      solve (evalP R) ((initialOfCoords z).lowerFace (upperLow k 1)),
      solve (evalP R) ((initialOfCoords z).lowerFace (upperLow k 2)), 0] := by
  fin_cases k <;> rfl

/-- If every lower solved value is scaled by the weight of its vertex, every upper face is
scaled entrywise (slots `0 … 6`). -/
theorem upFace_scaleZ (R : MvPolynomial (Fin 8) K) (t : Fin 16 → K) (z : Fin 11 → K)
    (hlow : ∀ ℓ, solve (evalP R) ((initialOfCoords (scaleZ t z)).lowerFace ℓ) =
      t (lowerVertex ℓ 7) * solve (evalP R) ((initialOfCoords z).lowerFace ℓ))
    (k : Fin 4) (j : Fin 8) (hj : j ≠ 7) :
    upFace R k (scaleZ t z) j = t (upperVertex k j) * upFace R k z j := by
  rw [upFace_eq, upFace_eq]
  fin_cases k <;> fin_cases j <;>
    first
    | exact absurd rfl hj
    | (simp only [Fin.isValue, upperLow, hlow]
       simp [scaleZ, upperCoord, upperVertex, lowerVertex, ini])

/-! ## Solving commutes with torus symmetries -/

theorem solve_congr_seven {Q : (Fin 8 → K) → K} {f g : Fin 8 → K}
    (h : ∀ j, j ≠ 7 → f j = g j) : solve Q f = solve Q g := by
  have e : ∀ c, update f 7 c = update g 7 c := fun c ↦ by
    funext j
    by_cases hj : j = 7
    · subst hj; simp
    · simp [update_of_ne hj, h j hj]
  simp only [solve, slope, e]

/-- A torus symmetry `a` multiplies the solved value by `a₇`. -/
theorem solve_mul {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hR0 : R ≠ 0) {a : Fin 8 → K}
    (ha : ∀ i, a i ≠ 0) (hs : IsTorusSymm R a) (x : Fin 8 → K) :
    solve (evalP R) (a * x) = a 7 * solve (evalP R) x := by
  have hQ := multiAffine_evalP hR
  obtain ⟨c, hc0, hc⟩ := hs.exists_eval ha hR0
  have key : ∀ y, evalP R (update (a * x) 7 y) = c * evalP R (update x 7 (y / a 7)) := by
    intro y
    rw [show update (a * x) 7 y = a * update x 7 (y / a 7) by
      funext j
      by_cases hj : j = 7
      · subst hj; simp [mul_div_cancel₀ _ (ha 7)]
      · simp [update_of_ne hj]]
    exact hc _
  simp only [solve, slope]
  rw [key 0, key 1, zero_div, hQ x 7 (1 / a 7)]
  by_cases hA : evalP R (update x 7 1) - evalP R (update x 7 0) = 0
  · rw [hA]; simp
  · have h7 := ha 7
    rw [show c * (evalP R (update x 7 0) + 1 / a 7 *
        (evalP R (update x 7 1) - evalP R (update x 7 0))) - c * evalP R (update x 7 0) =
        c / a 7 * (evalP R (update x 7 1) - evalP R (update x 7 0)) by ring,
      div_eq_iff (mul_ne_zero (div_ne_zero hc0 h7) hA)]
    field_simp

/-! ## The pointwise propagation step -/

/-- The four top values agree at a regular point of a GA rule. -/
theorem topVal_eq [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hGA : GenericAgree (evalP R)) {z : Fin 11 → K}
    (hz : MvPolynomial.eval z (regPoly (evalP R)) ≠ 0) (k k' : Fin 4) :
    topVal R k z = topVal R k' z := by
  have hQ := multiAffine_evalP hR
  obtain ⟨-, h1, h2, h3⟩ := (genericAgree_iff hQ).mp hGA
  obtain ⟨a2, a3, a4⟩ := (agree_iff_cross_eval hQ hz).mpr
    ⟨by rw [h1, map_zero], by rw [h2, map_zero], by rw [h3, map_zero]⟩
  have e : ∀ k, topVal R k z = topVal R 0 z := by
    intro k
    fin_cases k
    · rfl
    · exact a2.symm
    · exact a3.symm
    · exact a4.symm
  rw [e k, e k']

/-- **Pointwise step.** At two regular points `z, z'` of a GA rule, if the upper face `k₀`
of `z'` is the upper face of `z` scaled by a torus symmetry `α`, and the upper face `k` of
`z'` is that of `z` scaled by `β` with `β₇ = α₇`, then `R(β · ·)` vanishes at the upper
face `k` of `z` completed by its top value. -/
theorem graph_of_scaled [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hR0 : R ≠ 0) (hGA : GenericAgree (evalP R)) {z z' : Fin 11 → K}
    (hz : MvPolynomial.eval z (regPoly (evalP R)) ≠ 0)
    (hz' : MvPolynomial.eval z' (regPoly (evalP R)) ≠ 0) (k₀ k : Fin 4) {α β : Fin 8 → K}
    (hα0 : ∀ i, α i ≠ 0) (hα : IsTorusSymm R α)
    (h₀ : ∀ j, j ≠ 7 → upFace R k₀ z' j = α j * upFace R k₀ z j)
    (h₁ : ∀ j, j ≠ 7 → upFace R k z' j = β j * upFace R k z j) (hβ7 : β 7 = α 7) :
    eval (β * update (upFace R k z) 7 (topVal R k z)) R = 0 := by
  have hQ := multiAffine_evalP hR
  have hr' := (eightSlopeRegular_iff _).mp ((eval_regPoly_ne_zero_iff hQ z').mp hz')
  have hT₀ : topVal R k₀ z' = α 7 * topVal R k₀ z := by
    rw [topVal, solve_congr_seven (g := α * upFace R k₀ z) fun j hj ↦ by rw [h₀ j hj]; rfl,
      solve_mul hR hR0 hα0 hα]
  have hT : topVal R k z' = β 7 * topVal R k z := by
    rw [topVal_eq hR hGA hz' k k₀, hT₀, topVal_eq hR hGA hz k₀ k, hβ7]
  have e := (solve_spec hQ (upFace R k z') (hr'.2 k) (topVal R k z')).mpr rfl
  rw [hT] at e
  rw [show β * update (upFace R k z) 7 (topVal R k z) =
      update (upFace R k z') 7 (β 7 * topVal R k z) by
    funext j
    by_cases hj : j = 7
    · subst hj; simp
    · simp [update_of_ne hj, h₁ j hj]]
  exact e

/-! ## Theorem 10 and Theorem 10′, torus form -/

/-- **Theorem 10, torus form.** Let `R` be irreducible, multi-affine, GA, with `X₄, …, X₇`,
over an infinite field, and `t` a torus element on the 16 vertices. If `t` restricted to the
four lower cubes and to the upper cube `k₀` are torus symmetries of `R`, so is `t` restricted
to every upper cube. -/
theorem torusSymm_propagation [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars)
    (h6 : (6 : Fin 8) ∈ R.vars) (h7 : (7 : Fin 8) ∈ R.vars) (hGA : GenericAgree (evalP R))
    {t : Fin 16 → K} (ht : ∀ v, t v ≠ 0) (hlow : ∀ ℓ, IsTorusSymm R (t ∘ lowerVertex ℓ))
    {k₀ : Fin 4} (hup : IsTorusSymm R (t ∘ upperVertex k₀)) (k : Fin 4) :
    IsTorusSymm R (t ∘ upperVertex k) := by
  have hR0 := hirr.ne_zero
  have hreg := regPoly_ne_zero hirr hR h4 h5 h6 h7
  refine isTorusSymm_of_graph hirr hR h4 h5 h6 h7 k (fun i ↦ ht _)
    (G := regPoly (evalP R) * scalePoly (t ∘ ini) (regPoly (evalP R)))
    (mul_ne_zero hreg (scalePoly_ne_zero (fun v ↦ ht _) hreg)) fun z hz ↦ ?_
  rw [map_mul, eval_scalePoly] at hz
  have hl : ∀ ℓ, solve (evalP R) ((initialOfCoords (scaleZ t z)).lowerFace ℓ) =
      t (lowerVertex ℓ 7) * solve (evalP R) ((initialOfCoords z).lowerFace ℓ) := fun ℓ ↦ by
    rw [lowerFace_scaleZ]
    exact solve_mul hR hR0 (fun i ↦ ht _) (hlow ℓ) _
  exact graph_of_scaled hR hR0 hGA (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz) k₀ k
    (fun i ↦ ht _) hup (upFace_scaleZ R t z hl k₀) (upFace_scaleZ R t z hl k)
    (by simp [upperVertex_seven])

/-- The torus element `f` on the slots `j` and `7`, `1` elsewhere. -/
def pairScale (j : Fin 8) (f : K) : Fin 8 → K := fun i ↦ if i = 7 ∨ i = j then f else 1

theorem pairScale_ne_zero {j : Fin 8} {f : K} (hf : f ≠ 0) (i : Fin 8) : pairScale j f i ≠ 0 := by
  unfold pairScale
  split_ifs
  · exact hf
  · exact one_ne_zero

/-- A nonzero constant polynomial `B_ℓ = R(X₇ = 0)`: irreducibility with `X₄, X₇`. -/
theorem constPoly_ne_zero {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R) (hR : PolyMA R)
    (h4 : (4 : Fin 8) ∈ R.vars) : constPoly R ≠ 0 := by
  intro h0
  have e := eq_X_seven_mul_slopePoly_add hR
  rw [h0, add_zero] at e
  rw [mem_vars_iff_degreeOf_ne_zero] at h4
  rcases hirr.isUnit_or_isUnit e with hu | hu
  · obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have := congrArg (degreeOf 7) hc
    rw [degreeOf_X, degreeOf_C] at this
    simp at this
  · obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    apply h4
    rw [e, hc, degreeOf_mul_eq (X_ne_zero 7) (by rw [← hc]; exact hu.ne_zero), degreeOf_X,
      degreeOf_C]
    simp

/-- **Theorem 10′, torus form** (one unconstrained lower cube `L`, exponent `t_L = 1`). The
lower cube `L` need not respect `t`, provided every slot `j` of its solved value in an upper
cube carries the symmetries `pairScale j f`; the conclusion holds for upper cubes that, like
`k₀`, contain the solved value of `L`. -/
theorem torusSymm_propagation_free [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h4 : (4 : Fin 8) ∈ R.vars)
    (h5 : (5 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) {t : Fin 16 → K} (ht : ∀ v, t v ≠ 0) (L : Fin 4)
    (hlow : ∀ ℓ, ℓ ≠ L → IsTorusSymm R (t ∘ lowerVertex ℓ))
    (hfree : ∀ k' j, upperVertex k' j = lowerVertex L 7 → ∀ f : K, f ≠ 0 →
      IsTorusSymm R (pairScale j f))
    {k₀ : Fin 4} {j₀ : Fin 8} (hj₀ : upperVertex k₀ j₀ = lowerVertex L 7)
    (hup : IsTorusSymm R (t ∘ upperVertex k₀)) {k : Fin 4} {j₁ : Fin 8}
    (hj₁ : upperVertex k j₁ = lowerVertex L 7) : IsTorusSymm R (t ∘ upperVertex k) := by
  have hQ := multiAffine_evalP hR
  have hR0 := hirr.ne_zero
  have hreg := regPoly_ne_zero hirr hR h4 h5 h6 h7
  have hB : lowerB (evalP R) L ≠ 0 := by
    rw [lowerB_eq_rename hR]
    exact rename_ne_zero_of_injective (lowerCoord_injective L) (constPoly_ne_zero hirr hR h4)
  have hs : ∀ v, (t ∘ ini) v ≠ 0 := fun v ↦ ht _
  refine isTorusSymm_of_graph hirr hR h4 h5 h6 h7 k (fun i ↦ ht _)
    (G := regPoly (evalP R) * scalePoly (t ∘ ini) (regPoly (evalP R)) *
      (lowerB (evalP R) L * scalePoly (t ∘ ini) (lowerB (evalP R) L)))
    (mul_ne_zero (mul_ne_zero hreg (scalePoly_ne_zero hs hreg))
      (mul_ne_zero hB (scalePoly_ne_zero hs hB))) fun z hz ↦ ?_
  simp only [map_mul, eval_scalePoly] at hz
  have hz1 : MvPolynomial.eval z (regPoly (evalP R)) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hz2 : MvPolynomial.eval (scaleZ t z) (regPoly (evalP R)) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hb1 : MvPolynomial.eval z (lowerB (evalP R) L) ≠ 0 :=
    left_ne_zero_of_mul (right_ne_zero_of_mul hz)
  have hb2 : MvPolynomial.eval (scaleZ t z) (lowerB (evalP R) L) ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hz)
  -- the solved values of `L` at `z` and at the scaled point are nonzero
  have hy : ∀ w, MvPolynomial.eval w (regPoly (evalP R)) ≠ 0 →
      MvPolynomial.eval w (lowerB (evalP R) L) ≠ 0 →
      solve (evalP R) ((initialOfCoords w).lowerFace L) ≠ 0 := fun w hw hbw ↦ by
    have hr := (eightSlopeRegular_iff _).mp ((eval_regPoly_ne_zero_iff hQ w).mp hw)
    rw [eval_lowerB hQ] at hbw
    rw [solve]
    exact div_ne_zero (neg_ne_zero.mpr hbw) (hr.1 L)
  set y := solve (evalP R) ((initialOfCoords z).lowerFace L)
  set y' := solve (evalP R) ((initialOfCoords (scaleZ t z)).lowerFace L)
  have hy0 : y ≠ 0 := hy z hz1 hb1
  have hy0' : y' ≠ 0 := hy _ hz2 hb2
  set f := y' / (t (lowerVertex L 7) * y) with hf
  have hf0 : f ≠ 0 := div_ne_zero hy0' (mul_ne_zero (ht _) hy0)
  -- the corrected torus element: the solved value of `L` scaled by its actual ratio
  set t' := update t (lowerVertex L 7) (y' / y) with ht'
  have hzt : scaleZ t' z = scaleZ t z := by
    funext v
    simp [scaleZ, ht', update_of_ne (ini_ne_lowerVertex_seven v L)]
  have hl : ∀ ℓ, solve (evalP R) ((initialOfCoords (scaleZ t' z)).lowerFace ℓ) =
      t' (lowerVertex ℓ 7) * solve (evalP R) ((initialOfCoords z).lowerFace ℓ) := by
    intro ℓ
    rw [hzt]
    by_cases hℓ : ℓ = L
    · subst hℓ
      rw [ht', update_self, div_mul_cancel₀ _ hy0]
    · rw [ht', update_of_ne (fun h ↦ hℓ (lowerVertex_seven_injective h)), lowerFace_scaleZ]
      exact solve_mul hR hR0 (fun i ↦ ht _) (hlow ℓ hℓ) _
  -- the scaling of an upper cube containing `L`
  have hsc : ∀ (k' : Fin 4) (j' : Fin 8), upperVertex k' j' = lowerVertex L 7 →
      ∀ j, j ≠ 7 → upFace R k' (scaleZ t z) j =
        ((t ∘ upperVertex k') * pairScale j' f) j * upFace R k' z j := by
    intro k' j' hj' j hj
    rw [← hzt, upFace_scaleZ R t' z hl k' j hj]
    congr 1
    simp only [ht', comp_apply, Pi.mul_apply, pairScale]
    by_cases hjj : j = j'
    · subst hjj
      rw [hj', update_self]
      simp only [or_true, ↓reduceIte]
      rw [← mul_div_assoc, mul_div_mul_left _ _ (ht _)]
    · rw [update_of_ne (fun h ↦ hjj (upperVertex_injective k' (h.trans hj'.symm)))]
      simp [hj, hjj]
  have hα := hup.mul (hfree k₀ j₀ hj₀ f hf0)
  have hβ := hfree k j₁ hj₁ f hf0
  have e := graph_of_scaled hR hR0 hGA hz1 hz2 k₀ k
    (fun i ↦ mul_ne_zero (ht _) (pairScale_ne_zero hf0 i)) hα (hsc k₀ j₀ hj₀) (hsc k j₁ hj₁)
    (by simp [pairScale, upperVertex_seven])
  obtain ⟨c, hc0, hc⟩ := hβ.exists_eval (pairScale_ne_zero hf0) hR0
  rw [mul_comm (t ∘ upperVertex k), mul_assoc, hc] at e
  exact (mul_eq_zero.mp e).resolve_left hc0

/-! ## Weights -/

theorem prod_zpow_pow {f : K} (hf : f ≠ 0) (μ : Fin 8 → ℤ) (m : Fin 8 →₀ ℕ) :
    ∏ i, (f ^ μ i) ^ m i = f ^ (∑ i, μ i * (m i : ℤ)) := by
  rw [Finset.prod_congr rfl fun i _ ↦ by rw [← zpow_natCast, ← zpow_mul]]
  induction (Finset.univ : Finset (Fin 8)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hf]

/-- A weight gives the torus symmetries `fᵘ` for every `f ≠ 0`. -/
theorem IsWeightOf.isTorusSymm {R : MvPolynomial (Fin 8) K} {μ : Fin 8 → ℤ}
    (h : IsWeightOf R μ) {f : K} (hf : f ≠ 0) : IsTorusSymm R fun i ↦ f ^ μ i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨f ^ c, fun m hm ↦ by rw [prod_zpow_pow hf, hc m hm]⟩

theorem two_zpow_injective [CharZero K] : Injective fun n : ℤ ↦ (2 : K) ^ n := by
  intro a b h
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hd : (2 : K) ^ (a - b) = 1 := by
    simp only at h
    rw [zpow_sub₀ h2, h, div_self (zpow_ne_zero _ h2)]
  have key : ∀ n : ℕ, (2 : K) ^ n = 1 → n = 0 := fun n hn ↦ by
    have : ((2 ^ n : ℕ) : K) = ((1 : ℕ) : K) := by push_cast; exact hn
    have := Nat.cast_injective this
    simpa using this
  rcases Int.eq_nat_or_neg (a - b) with ⟨n, hn | hn⟩
  · rw [hn, zpow_natCast] at hd
    have := key n hd
    omega
  · rw [hn, zpow_neg, zpow_natCast, inv_eq_one] at hd
    have := key n hd
    omega

/-- In characteristic `0`, the torus symmetry `2ᵘ` gives the weight `μ`. -/
theorem isWeightOf_of_isTorusSymm_two [CharZero K] {R : MvPolynomial (Fin 8) K}
    {μ : Fin 8 → ℤ} (h : IsTorusSymm R fun i ↦ (2 : K) ^ μ i) : IsWeightOf R μ := by
  obtain ⟨c, hc⟩ := h
  rcases R.support.eq_empty_or_nonempty with he | ⟨m₀, hm₀⟩
  · exact ⟨0, fun m hm ↦ by simp [he] at hm⟩
  · refine ⟨∑ i, μ i * (m₀ i : ℤ), fun m hm ↦ two_zpow_injective (K := K) ?_⟩
    simp only
    rw [← prod_zpow_pow two_ne_zero, ← prod_zpow_pow two_ne_zero, hc m hm, hc m₀ hm₀]

theorem isWeightOf_iff_isTorusSymm_two [CharZero K] {R : MvPolynomial (Fin 8) K}
    {μ : Fin 8 → ℤ} : IsWeightOf R μ ↔ IsTorusSymm R fun i ↦ (2 : K) ^ μ i :=
  ⟨fun h ↦ h.isTorusSymm two_ne_zero, isWeightOf_of_isTorusSymm_two⟩

/-- `e_j + e₇ ∈ Λ(R)` gives the torus symmetries `pairScale j f`. -/
theorem isTorusSymm_pairScale {R : MvPolynomial (Fin 8) K} {j : Fin 8} (hj : j ≠ 7)
    (h : IsWeightOf R (Pi.single j 1 + Pi.single 7 1)) {f : K} (hf : f ≠ 0) :
    IsTorusSymm R (pairScale j f) := by
  convert h.isTorusSymm hf using 1
  funext i
  simp only [pairScale, Pi.add_apply, Pi.single_apply]
  by_cases h7 : i = 7
  · subst h7; simp [Ne.symm hj]
  · by_cases hij : i = j
    · subst hij; simp [h7]
    · simp [h7, hij]

/-! ## Theorem 10 and Theorem 10′, weight form -/

/-- **Theorem 10 (weight propagation)** (§R2.1, statement of §R7). Let `R` be irreducible,
multi-affine, GA, with `X₄, …, X₇`, over a field of characteristic `0`, and `w` a weight on the
16 vertices of the 4-cube. If `w` restricted to the four lower cubes and to the upper cube
`k₀` lies in `Λ(R)`, then `w` restricted to every upper cube lies in `Λ(R)`. -/
theorem weight_propagation [CharZero K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars)
    (h6 : (6 : Fin 8) ∈ R.vars) (h7 : (7 : Fin 8) ∈ R.vars) (hGA : GenericAgree (evalP R))
    (w : Fin 16 → ℤ) (hlow : ∀ ℓ : Fin 4, IsWeightOf R (w ∘ lowerVertex ℓ)) (k₀ : Fin 4)
    (hup : IsWeightOf R (w ∘ upperVertex k₀)) :
    ∀ k : Fin 4, IsWeightOf R (w ∘ upperVertex k) := fun k ↦
  isWeightOf_of_isTorusSymm_two <| torusSymm_propagation (t := fun v ↦ (2 : K) ^ w v) hirr hR
    h4 h5 h6 h7 hGA (fun _ ↦ zpow_ne_zero _ two_ne_zero)
    (fun ℓ ↦ (hlow ℓ).isTorusSymm two_ne_zero) (k₀ := k₀) (hup.isTorusSymm two_ne_zero) k

/-- **Theorem 10′ (one unconstrained lower cube, `t_L = 1`)** (§R2.1). As
`weight_propagation`, but the lower cube `L` is unconstrained, provided every slot `j` of its
solved value in an upper cube has `e_j + e₇ ∈ Λ(R)`; the conclusion holds for every upper cube
`k` that contains the solved value of `L`, as `k₀` does. -/
theorem weight_propagation_free [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h4 : (4 : Fin 8) ∈ R.vars)
    (h5 : (5 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars) (h7 : (7 : Fin 8) ∈ R.vars)
    (hGA : GenericAgree (evalP R)) (w : Fin 16 → ℤ) (L : Fin 4)
    (hlow : ∀ ℓ : Fin 4, ℓ ≠ L → IsWeightOf R (w ∘ lowerVertex ℓ))
    (hfree : ∀ (k' : Fin 4) (j : Fin 8), upperVertex k' j = lowerVertex L 7 →
      IsWeightOf R (Pi.single j 1 + Pi.single 7 1))
    {k₀ : Fin 4} {j₀ : Fin 8} (hj₀ : upperVertex k₀ j₀ = lowerVertex L 7)
    (hup : IsWeightOf R (w ∘ upperVertex k₀)) {k : Fin 4} {j₁ : Fin 8}
    (hj₁ : upperVertex k j₁ = lowerVertex L 7) : IsWeightOf R (w ∘ upperVertex k) :=
  isWeightOf_of_isTorusSymm_two <| torusSymm_propagation_free (t := fun v ↦ (2 : K) ^ w v)
    hirr hR h4 h5 h6 h7 hGA (fun _ ↦ zpow_ne_zero _ two_ne_zero) L
    (fun ℓ hℓ ↦ (hlow ℓ hℓ).isTorusSymm two_ne_zero)
    (fun k' j hj _ hf ↦ isTorusSymm_pairScale (upperVertex_ne_top hj) (hfree k' j hj) hf)
    hj₀ (hup.isTorusSymm two_ne_zero) hj₁

end IntegrableSystems.CubeType.WeightPropagation
