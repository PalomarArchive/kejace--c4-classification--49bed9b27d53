module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lemma141

/-!
# S1 sub-case (A): Theorem 40 Steps 1 and 2 (ticket O2F-69, analytic part)

Jet tower `docs/conjectures/o2-jet-tower.md` §40 Steps 1, 2; gap note
`docs/conjectures/o2-conjS-gaps.md` §§4.1, 4.2 (and §7.4 items 2, 3 of the tickets).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function MvPolynomial O2MainConditional O2LevelIdeal O2ConjS

noncomputable section

variable {K : Type*} [Field K]

/-! ## The first derivative of `homog` along a polynomial path -/

private theorem coeff_one_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial K) :
    (∏ i ∈ s, f i).coeff 1 = ∑ i ∈ s, (f i).coeff 1 * ∏ k ∈ s.erase i, (f k).coeff 0 := by
  have h := congrArg (fun p : Polynomial K ↦ p.coeff 0)
    (Polynomial.derivative_prod_finset (s := s) (f := f))
  simp only [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff, Polynomial.mul_coeff_zero,
    Polynomial.coeff_zero_prod] at h
  simpa [mul_comm] using h

theorem homog_eq_sum_prod {A : Type*} [CommRing A] [Algebra K A] (Q : (Fin 8 → K) → K)
    (n d : Fin 8 → A) :
    homog Q n d = ∑ S : Finset (Fin 8),
      algebraMap K A (Q (boolVec S)) * ∏ j, (if j ∈ S then n j else d j - n j) := by
  unfold homog
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_ite]
  congr 3
  · ext j; simp
  · ext j; simp

/-- **The derivative of `homog`**: the `ε¹` coefficient along a polynomial path is the sum over the
slots of `homog` with that slot replaced by its derivative pair. -/
theorem coeff_one_homog (Q : (Fin 8 → K) → K) (n d : Fin 8 → Polynomial K) :
    (homog Q n d).coeff 1 = ∑ j, homog Q (update (fun k ↦ (n k).coeff 0) j ((n j).coeff 1))
      (update (fun k ↦ (d k).coeff 0) j ((d j).coeff 1)) := by
  rw [homog_eq_sum_prod, Polynomial.finsetSum_coeff]
  simp_rw [homog_eq_sum_prod]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, coeff_one_prod', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, update_self]
  have e : ∏ k ∈ Finset.univ.erase j, (if k ∈ S then update (fun k ↦ (n k).coeff 0) j
      ((n j).coeff 1) k else update (fun k ↦ (d k).coeff 0) j ((d j).coeff 1) k -
        update (fun k ↦ (n k).coeff 0) j ((n j).coeff 1) k) =
      ∏ k ∈ Finset.univ.erase j, (if k ∈ S then n k else d k - n k).coeff 0 := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj := Finset.ne_of_mem_erase hk
    split_ifs <;> simp [update_of_ne hkj, Polynomial.coeff_sub]
  rw [e]
  split_ifs <;> simp [Polynomial.coeff_sub]

/-- **`homog` is affine in each pair** (slot `j` version of `homog_update_seven`). -/
theorem homog_update_pairS1 {A : Type*} [CommRing A] [Algebra K A] (Q : (Fin 8 → K) → K)
    (n d : Fin 8 → A) (j : Fin 8) (u v : A) :
    homog Q (update n j u) (update d j v) =
      u * homog Q (update n j 1) (update d j 1) + (v - u) * homog Q (update n j 0) (update d j 1) := by
  simp only [homog_eq_sum_prod, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self]
  have e : ∀ x y : A, ∏ k ∈ Finset.univ.erase j,
      (if k ∈ S then update n j x k else update d j y k - update n j x k) =
      ∏ k ∈ Finset.univ.erase j, (if k ∈ S then n k else d k - n k) := fun x y ↦
    Finset.prod_congr rfl fun k hk ↦ by
      simp only [update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [e u v, e 1 1, e 0 1]
  split_ifs <;> ring

/-! ## The cancellation of the lower corrections -/

variable [Infinite K] {R : MvPolynomial (Fin 8) K}

/-- The combination `δ·(top (1,0)) − γ·(top (0,1))` of an upper homogenisation. -/
def topComb (R : MvPolynomial (Fin 8) K) (gb db : K) (n d : Fin 8 → K) : K :=
  db * homog (evalP R) (update n 7 1) (update d 7 0) - gb * homog (evalP R) (update n 7 0) (update d 7 1)

omit [Infinite K] in
theorem topComb_update (gb db : K) (n d : Fin 8 → K) {s : Fin 8} (hs : s ≠ 7) :
    topComb R gb db n d = n s * topComb R gb db (update n s 1) (update d s 1) +
      (d s - n s) * topComb R gb db (update n s 0) (update d s 1) := by
  have key : ∀ x y : K, homog (evalP R) (update n 7 x) (update d 7 y) =
      n s * homog (evalP R) (update (update n s 1) 7 x) (update (update d s 1) 7 y) +
        (d s - n s) * homog (evalP R) (update (update n s 0) 7 x) (update (update d s 1) 7 y) := by
    intro x y
    have h1 : update n 7 x = update (update n 7 x) s (n s) := by
      conv_rhs => rw [show n s = update n 7 x s from (update_of_ne hs x n).symm, update_eq_self]
    have h2 : update d 7 y = update (update d 7 y) s (d s) := by
      conv_rhs => rw [show d s = update d 7 y s from (update_of_ne hs y d).symm, update_eq_self]
    rw [h1, h2, homog_update_pairS1]
    simp only [← update_comm hs]
  unfold topComb
  rw [key, key]
  ring

omit [Infinite K] in
/-- `update d 7 1 = 1` when the other slots of `d` are `1`. -/
private theorem update_seven_one {d : Fin 8 → K} (h : ∀ k, k ≠ 7 → d k = 1) :
    update d 7 1 = 1 := by
  funext k
  by_cases hk : k = 7
  · subst hk; simp
  · simp [update_of_ne hk, h k hk]

/-- **The lower corrections cancel** (Theorem 40 Step 1, "the `O(ε)` corrections of the lower
values do not enter"): if `γ̄·R = δ̄·∂₇R` at every point `(a₁; a₂, a₂, a₂; Y; 0)`, then
`δ̄·top(1,0) − γ̄·top(0,1) = 0` for every upper homogenisation with the slots `0..3` at
`(a₁; a₂, a₂, a₂)`. -/
theorem topComb_eq_zero (hR : PolyMA R) {a1 a2 gb db : K}
    (hRE : ∀ Y : Fin 3 → K, gb * eval (piPt a1 a2 Y 0) R = db * eval (piPt a1 a2 Y 0) (pderiv 7 R))
    (n d : Fin 8 → K) (hn0 : n 0 = a1) (hn1 : n 1 = a2) (hn2 : n 2 = a2) (hn3 : n 3 = a2)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1) (hd2 : d 2 = 1) (hd3 : d 3 = 1) :
    topComb R gb db n d = 0 := by
  -- all lower `d` equal to one
  have s0 : ∀ n d : Fin 8 → K, n 0 = a1 → n 1 = a2 → n 2 = a2 → n 3 = a2 →
      (∀ k, k ≠ 7 → d k = 1) → topComb R gb db n d = 0 := by
    intro n d h0 h1 h2 h3 hd
    have e : update n 7 0 = piPt a1 a2 ![n 4, n 5, n 6] 0 := by
      funext k; fin_cases k <;> simp [piPt, update, h0, h1, h2, h3]
    unfold topComb
    rw [update_seven_one hd, homog_one (multiAffine_evalP hR),
      show update d 7 0 = update (1 : Fin 8 → K) 7 0 by rw [← update_seven_one hd, update_idem],
      homog_update_seven, show update (1 : Fin 8 → K) 7 1 = 1 by simp,
      homog_one (multiAffine_evalP hR), homog_one (multiAffine_evalP hR)]
    simp only [evalP]
    have h71 : update n 7 1 = update (update n 7 0) 7 1 := by rw [update_idem]
    have h70 : update n 7 0 = update (update n 7 0) 7 0 := by rw [update_idem]
    rw [h71, O2ConjSInfra.eval_update_seven hR, h70, O2ConjSInfra.eval_update_seven hR,
      ← h70, e]
    have := hRE ![n 4, n 5, n 6]
    have hz : eval (piPt a1 a2 ![n 4, n 5, n 6] 0) R =
        eval (piPt a1 a2 ![n 4, n 5, n 6] 0) (zs 7 R) := by
      conv_lhs => rw [piPt_update, O2ConjSInfra.eval_update_seven hR]
      ring
    linear_combination -this + gb * hz
  have hk : ∀ d : Fin 8 → K, d 0 = 1 → d 1 = 1 → d 2 = 1 → d 3 = 1 → d 4 = 1 → d 5 = 1 →
      d 6 = 1 → ∀ k, k ≠ 7 → d k = 1 := by
    intro d e0 e1 e2 e3 e4 e5 e6 k hk
    fin_cases k <;> simp_all
  have upd : ∀ (m : Fin 8 → K) (s : Fin 8) (x : K) (k : Fin 8), k ≠ s → update m s x k = m k :=
    fun m s x k hk ↦ update_of_ne hk _ _
  -- slot 4
  have s1 : ∀ n d : Fin 8 → K, n 0 = a1 → n 1 = a2 → n 2 = a2 → n 3 = a2 → d 0 = 1 → d 1 = 1 →
      d 2 = 1 → d 3 = 1 → d 5 = 1 → d 6 = 1 → topComb R gb db n d = 0 := by
    intro n d h0 h1 h2 h3 e0 e1 e2 e3 e5 e6
    rw [topComb_update gb db n d (s := 4) (by decide)]
    rw [s0 _ _ (by rw [upd _ _ _ _ (by decide)]; exact h0) (by rw [upd _ _ _ _ (by decide)]; exact h1)
      (by rw [upd _ _ _ _ (by decide)]; exact h2) (by rw [upd _ _ _ _ (by decide)]; exact h3)
      (hk _ (by rw [upd _ _ _ _ (by decide)]; exact e0) (by rw [upd _ _ _ _ (by decide)]; exact e1)
        (by rw [upd _ _ _ _ (by decide)]; exact e2) (by rw [upd _ _ _ _ (by decide)]; exact e3)
        (by simp) (by rw [upd _ _ _ _ (by decide)]; exact e5) (by rw [upd _ _ _ _ (by decide)]; exact e6))]
    rw [s0 _ _ (by rw [upd _ _ _ _ (by decide)]; exact h0) (by rw [upd _ _ _ _ (by decide)]; exact h1)
      (by rw [upd _ _ _ _ (by decide)]; exact h2) (by rw [upd _ _ _ _ (by decide)]; exact h3)
      (hk _ (by rw [upd _ _ _ _ (by decide)]; exact e0) (by rw [upd _ _ _ _ (by decide)]; exact e1)
        (by rw [upd _ _ _ _ (by decide)]; exact e2) (by rw [upd _ _ _ _ (by decide)]; exact e3)
        (by simp) (by rw [upd _ _ _ _ (by decide)]; exact e5) (by rw [upd _ _ _ _ (by decide)]; exact e6))]
    ring
  -- slot 5
  have s2 : ∀ n d : Fin 8 → K, n 0 = a1 → n 1 = a2 → n 2 = a2 → n 3 = a2 → d 0 = 1 → d 1 = 1 →
      d 2 = 1 → d 3 = 1 → d 6 = 1 → topComb R gb db n d = 0 := by
    intro n d h0 h1 h2 h3 e0 e1 e2 e3 e6
    rw [topComb_update gb db n d (s := 5) (by decide)]
    rw [s1 _ _ (by rw [upd _ _ _ _ (by decide)]; exact h0) (by rw [upd _ _ _ _ (by decide)]; exact h1) (by rw [upd _ _ _ _ (by decide)]; exact h2) (by rw [upd _ _ _ _ (by decide)]; exact h3) (by rw [upd _ _ _ _ (by decide)]; exact e0) (by rw [upd _ _ _ _ (by decide)]; exact e1) (by rw [upd _ _ _ _ (by decide)]; exact e2) (by rw [upd _ _ _ _ (by decide)]; exact e3) (by simp) (by rw [upd _ _ _ _ (by decide)]; exact e6), s1 _ _ (by rw [upd _ _ _ _ (by decide)]; exact h0) (by rw [upd _ _ _ _ (by decide)]; exact h1) (by rw [upd _ _ _ _ (by decide)]; exact h2) (by rw [upd _ _ _ _ (by decide)]; exact h3) (by rw [upd _ _ _ _ (by decide)]; exact e0) (by rw [upd _ _ _ _ (by decide)]; exact e1) (by rw [upd _ _ _ _ (by decide)]; exact e2) (by rw [upd _ _ _ _ (by decide)]; exact e3) (by simp) (by rw [upd _ _ _ _ (by decide)]; exact e6)]
    ring
  -- slot 6
  have s3 : ∀ n d : Fin 8 → K, n 0 = a1 → n 1 = a2 → n 2 = a2 → n 3 = a2 → d 0 = 1 → d 1 = 1 →
      d 2 = 1 → d 3 = 1 → topComb R gb db n d = 0 := by
    intro n d h0 h1 h2 h3 e0 e1 e2 e3
    rw [topComb_update gb db n d (s := 6) (by decide)]
    rw [s2 _ _ (by rw [upd _ _ _ _ (by decide)]; exact h0) (by rw [upd _ _ _ _ (by decide)]; exact h1) (by rw [upd _ _ _ _ (by decide)]; exact h2) (by rw [upd _ _ _ _ (by decide)]; exact h3) (by rw [upd _ _ _ _ (by decide)]; exact e0) (by rw [upd _ _ _ _ (by decide)]; exact e1) (by rw [upd _ _ _ _ (by decide)]; exact e2) (by rw [upd _ _ _ _ (by decide)]; exact e3) (by simp), s2 _ _ (by rw [upd _ _ _ _ (by decide)]; exact h0) (by rw [upd _ _ _ _ (by decide)]; exact h1) (by rw [upd _ _ _ _ (by decide)]; exact h2) (by rw [upd _ _ _ _ (by decide)]; exact h3) (by rw [upd _ _ _ _ (by decide)]; exact e0) (by rw [upd _ _ _ _ (by decide)]; exact e1) (by rw [upd _ _ _ _ (by decide)]; exact e2) (by rw [upd _ _ _ _ (by decide)]; exact e3) (by simp)]
    ring
  exact s3 n d hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3

omit [Infinite K] in
/-- `topComb` with slot `j` at `(u, 0)` is `u` times its value at `(1, 0)`. -/
theorem topComb_scale (gb db : K) (n d : Fin 8 → K) {j : Fin 8} (hj : j ≠ 7) (u : K) :
    topComb R gb db (update n j u) (update d j 0) =
      u * topComb R gb db (update n j 1) (update d j 0) := by
  rw [topComb_update gb db _ _ hj, topComb_update gb db (update n j 1) _ hj]
  simp only [update_self, update_idem]
  ring

omit [Infinite K] in
/-- `topComb` with a zero pair in slot `j` vanishes. -/
theorem topComb_zero_pair (gb db : K) (n d : Fin 8 → K) {j : Fin 8} (hj : j ≠ 7) :
    topComb R gb db (update n j 0) (update d j 0) = 0 := by
  have := topComb_scale (R := R) gb db n d hj 0
  rwa [zero_mul] at this

omit [Infinite K] in
theorem homog_zero_pair {A : Type*} [CommRing A] [Algebra K A] (Q : (Fin 8 → K) → K)
    (n d : Fin 8 → A) (j : Fin 8) : homog Q (update n j 0) (update d j 0) = 0 := by
  rw [homog_update_pairS1]; ring

/-! ## The `ε¹` coefficients of the upper terms -/

/-- The data coordinates of the four non-lower slots of upper cube `i`. -/
def upSlotIdx : Fin 4 → Fin 4 → Fin 11 := ![![1, 5, 6, 7], ![2, 5, 8, 9], ![3, 6, 8, 10], ![4, 7, 9, 10]]

/-- The slots `0..3`. -/
def slot4 : Fin 4 → Fin 8 := ![0, 1, 2, 3]

private def exNb (a : Fin 3 → K) (b : Fin 4 → K) (c : K) : Fin 4 → Fin 8 → K :=
  ![![a 1, a 2, a 2, a 2, -b 0, -b 1, -b 2, c],
    ![a 1, a 2, a 2, a 2, -b 0, -b 1, -b 3, c],
    ![a 1, a 2, a 2, a 2, -b 0, -b 2, -b 3, c],
    ![a 1, a 2, a 2, a 2, -b 1, -b 2, -b 3, c]]

private def exDb (α : Fin 4 → K) (c : K) : Fin 4 → Fin 8 → K :=
  ![![1, 1, 1, 1, α 0, α 1, α 2, c],
    ![1, 1, 1, 1, α 0, α 1, α 3, c],
    ![1, 1, 1, 1, α 0, α 2, α 3, c],
    ![1, 1, 1, 1, α 1, α 2, α 3, c]]

private def upN1b (L : Fin 11 → Polynomial K) (B : Fin 4 → Polynomial K) (c : Polynomial K) :
    Fin 4 → Fin 8 → Polynomial K :=
  ![![L 1, L 5, L 6, L 7, -B 0, -B 1, -B 2, c],
    ![L 2, L 5, L 8, L 9, -B 0, -B 1, -B 3, c],
    ![L 3, L 6, L 8, L 10, -B 0, -B 2, -B 3, c],
    ![L 4, L 7, L 9, L 10, -B 1, -B 2, -B 3, c]]

private def upD1b (D : Fin 4 → Polynomial K) (c : Polynomial K) : Fin 4 → Fin 8 → Polynomial K :=
  ![![1, 1, 1, 1, D 0, D 1, D 2, c],
    ![1, 1, 1, 1, D 0, D 1, D 3, c],
    ![1, 1, 1, 1, D 0, D 2, D 3, c],
    ![1, 1, 1, 1, D 1, D 2, D 3, c]]

omit [Infinite K] in
private theorem exN_eq_b (a : Fin 3 → K) (ξ : Fin 11 → K) (c : K) :
    exN R a ξ c = exNb a (fun ℓ ↦ (aeval (dataLine a ξ) (lowerB (evalP R) ℓ)).coeff 1) c := rfl

omit [Infinite K] in
private theorem exD_eq_b (a : Fin 3 → K) (ξ : Fin 11 → K) (c : K) :
    exD R a ξ c = exDb (fun ℓ ↦ (aeval (dataLine a ξ) (lowerA (evalP R) ℓ)).coeff 1) c := rfl

omit [Infinite K] in
private theorem upN1_eq_b (a : Fin 3 → K) (ξ : Fin 11 → K) (c : Polynomial K) :
    upN1 R a ξ c = upN1b (dataLine a ξ) (lowB1 R a ξ) c := rfl

omit [Infinite K] in
private theorem upD1_eq_b (a : Fin 3 → K) (ξ : Fin 11 → K) (c : Polynomial K) :
    upD1 R a ξ c = upD1b (lowA1 R a ξ) c := rfl

omit [Infinite K] in
theorem exN_eq_update (a : Fin 3 → K) (ξ : Fin 11 → K) (c : K) (i : Fin 4) :
    exN R a ξ c i = update (exN R a ξ 0 i) 7 c := by
  rw [exN_eq_b, exN_eq_b]
  funext k; fin_cases i <;> fin_cases k <;> simp [exNb]

omit [Infinite K] in
theorem exD_eq_update (a : Fin 3 → K) (ξ : Fin 11 → K) (c : K) (i : Fin 4) :
    exD R a ξ c i = update (exD R a ξ 1 i) 7 c := by
  rw [exD_eq_b, exD_eq_b]
  funext k; fin_cases i <;> fin_cases k <;> simp [exDb]

omit [Infinite K] in
theorem coeff_zero_upN1 (a : Fin 3 → K) (ξ : Fin 11 → K) (c : Polynomial K) (i : Fin 4) :
    (fun k ↦ (upN1 R a ξ c i k).coeff 0) = exN R a ξ (c.coeff 0) i := by
  rw [← evalZero_upN1 (K := K)]; funext k; rw [evalZero_apply]

omit [Infinite K] in
theorem coeff_zero_upD1 (a : Fin 3 → K) (ξ : Fin 11 → K) (c : Polynomial K) (i : Fin 4) :
    (fun k ↦ (upD1 R a ξ c i k).coeff 0) = exD R a ξ (c.coeff 0) i := by
  rw [← evalZero_upD1 (K := K)]; funext k; rw [evalZero_apply]

omit [Infinite K] in
theorem upN1_ne_seven (a : Fin 3 → K) (ξ : Fin 11 → K) (c c' : Polynomial K) (i : Fin 4)
    {k : Fin 8} (hk : k ≠ 7) : upN1 R a ξ c i k = upN1 R a ξ c' i k := by
  rw [upN1_eq_b, upN1_eq_b]
  fin_cases i <;> fin_cases k <;> simp [upN1b] at hk ⊢

omit [Infinite K] in
theorem upD1_ne_seven (a : Fin 3 → K) (ξ : Fin 11 → K) (c c' : Polynomial K) (i : Fin 4)
    {k : Fin 8} (hk : k ≠ 7) : upD1 R a ξ c i k = upD1 R a ξ c' i k := by
  rw [upD1_eq_b, upD1_eq_b]
  fin_cases i <;> fin_cases k <;> simp [upD1b] at hk ⊢

omit [Infinite K] in
theorem coeff_one_upN1_slot4 (a : Fin 3 → K) (ξ : Fin 11 → K) (c : Polynomial K) (i k : Fin 4) :
    (upN1 R a ξ c i (slot4 k)).coeff 1 = ξ (upSlotIdx i k) := by
  fin_cases i <;> fin_cases k <;> simp [upN1, slot4, upSlotIdx, dataLine]

omit [Infinite K] in
theorem coeff_one_upD1_slot4 (a : Fin 3 → K) (ξ : Fin 11 → K) (c : Polynomial K) (i k : Fin 4) :
    (upD1 R a ξ c i (slot4 k)).coeff 1 = 0 := by
  fin_cases i <;> fin_cases k <;> simp [upD1, slot4, Polynomial.coeff_one]

/-- **Theorem 40 Step 1** (the lower corrections cancel): `δ̄·A¹ᵢ − γ̄·B¹ᵢ` only sees the
deviations of the four non-lower slots. -/
theorem lineComb_coeff_one (hR : PolyMA R) {a : Fin 3 → K} {gb db : K}
    (hRE : ∀ Y : Fin 3 → K,
      gb * eval (piPt (a 1) (a 2) Y 0) R = db * eval (piPt (a 1) (a 2) Y 0) (pderiv 7 R))
    (ξ : Fin 11 → K) (i : Fin 4) :
    db * (lineA R a ξ i).coeff 1 - gb * (lineB R a ξ i).coeff 1 =
      ∑ k : Fin 4, ξ (upSlotIdx i k) *
        topComb R gb db (update (exN R a ξ 0 i) (slot4 k) 1) (update (exD R a ξ 1 i) (slot4 k) 0) := by
  unfold lineA lineB
  rw [coeff_one_homog, coeff_one_homog, coeff_zero_upN1, coeff_zero_upN1, coeff_zero_upD1,
    coeff_zero_upD1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [Polynomial.coeff_one_zero, Polynomial.coeff_zero]
  -- each slot
  have term : ∀ j : Fin 8, j ≠ 7 →
      db * homog (evalP R) (update (exN R a ξ 1 i) j ((upN1 R a ξ 1 i j).coeff 1))
          (update (exD R a ξ 0 i) j ((upD1 R a ξ 0 i j).coeff 1)) -
        gb * homog (evalP R) (update (exN R a ξ 0 i) j ((upN1 R a ξ 0 i j).coeff 1))
          (update (exD R a ξ 1 i) j ((upD1 R a ξ 1 i j).coeff 1)) =
      topComb R gb db (update (exN R a ξ 0 i) j ((upN1 R a ξ 0 i j).coeff 1))
        (update (exD R a ξ 1 i) j ((upD1 R a ξ 1 i j).coeff 1)) := by
    intro j hj
    rw [upN1_ne_seven a ξ 1 0 i hj, upD1_ne_seven a ξ 0 1 i hj, exN_eq_update a ξ 1,
      exD_eq_update a ξ 0, topComb]
    simp only [update_comm hj]
    rw [← exN_eq_update a ξ 0, ← exD_eq_update a ξ 1]
  have low : ∀ j : Fin 8, j = 4 ∨ j = 5 ∨ j = 6 →
      topComb R gb db (update (exN R a ξ 0 i) j ((upN1 R a ξ 0 i j).coeff 1))
        (update (exD R a ξ 1 i) j ((upD1 R a ξ 1 i j).coeff 1)) = 0 := by
    intro j hj
    rcases hj with rfl | rfl | rfl <;>
      refine topComb_eq_zero hR hRE _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      fin_cases i <;> simp [exN, exD, update]
  have top : db * homog (evalP R) (update (exN R a ξ 1 i) 7 ((upN1 R a ξ 1 i 7).coeff 1))
        (update (exD R a ξ 0 i) 7 ((upD1 R a ξ 0 i 7).coeff 1)) -
      gb * homog (evalP R) (update (exN R a ξ 0 i) 7 ((upN1 R a ξ 0 i 7).coeff 1))
        (update (exD R a ξ 1 i) 7 ((upD1 R a ξ 1 i 7).coeff 1)) = 0 := by
    have e1 : ∀ c : Polynomial K, (upN1 R a ξ c i 7).coeff 1 = c.coeff 1 := by
      intro c; fin_cases i <;> rfl
    have e2 : ∀ c : Polynomial K, (upD1 R a ξ c i 7).coeff 1 = c.coeff 1 := by
      intro c; fin_cases i <;> rfl
    rw [e1, e1, e2, e2]
    simp only [Polynomial.coeff_one, Polynomial.coeff_zero, one_ne_zero, ite_false,
      homog_zero_pair]
    ring
  rw [Fin.sum_univ_eight, Fin.sum_univ_four]
  rw [term 0 (by decide), term 1 (by decide), term 2 (by decide), term 3 (by decide),
    term 4 (by decide), term 5 (by decide), term 6 (by decide), top,
    low 4 (by simp), low 5 (by simp), low 6 (by simp)]
  have sc : ∀ k : Fin 4, topComb R gb db (update (exN R a ξ 0 i) (slot4 k)
      ((upN1 R a ξ 0 i (slot4 k)).coeff 1)) (update (exD R a ξ 1 i) (slot4 k)
      ((upD1 R a ξ 1 i (slot4 k)).coeff 1)) = ξ (upSlotIdx i k) *
        topComb R gb db (update (exN R a ξ 0 i) (slot4 k) 1) (update (exD R a ξ 1 i) (slot4 k) 0) := by
    intro k
    rw [coeff_one_upN1_slot4, coeff_one_upD1_slot4, topComb_scale]
    fin_cases k <;> decide
  have := sc 0; have := sc 1; have := sc 2; have := sc 3
  simp only [slot4] at *
  simp_all

/-! ## The non-lower contributions on a fibre -/

/-- `δ̄·(R(m, 1) − R(m, 0)) − γ̄·R(m, 0)`, i.e. `δ̄·∂₇R − γ̄·R` at `m` (slot 7 ignored). -/
def tc1 (R : MvPolynomial (Fin 8) K) (gb db : K) (m : Fin 8 → K) : K :=
  db * (eval (update m 7 1) R - eval (update m 7 0) R) - gb * eval (update m 7 0) R

/-- The coefficient of the deviation of non-lower slot `k` in `ζ`: the difference of `tc1` in
slot `k` (`δ̄·∂_k∂₇R − γ̄·∂_kR` at `(a₁; a₂, a₂, a₂; Y; 0)`). -/
def ecoef (R : MvPolynomial (Fin 8) K) (gb db a1 a2 : K) (Y : Fin 3 → K) (k : Fin 4) : K :=
  tc1 R gb db (update (piPt a1 a2 Y 0) (slot4 k) 1) - tc1 R gb db (update (piPt a1 a2 Y 0) (slot4 k) 0)

/-- **The first-order top of upper cube `l`**, cleared: `w_l = Σ_k ξ_{l,k}·ecoef_k(Yˡ)` with
`Yˡ = t ∘ triIdx l` (the paper's `γ²P′(Yˡ)·ζ_l`). -/
def wz (R : MvPolynomial (Fin 8) K) (gb db : K) (a : Fin 3 → K) (t : Fin 4 → K) (ξ : Fin 11 → K)
    (l : Fin 4) : K :=
  ∑ k : Fin 4, ξ (upSlotIdx l k) * ecoef R gb db (a 1) (a 2) (t ∘ triIdx l) k

omit [Infinite K] in
theorem topComb_ones (hR : PolyMA R) (gb db : K) (m : Fin 8 → K) :
    topComb R gb db m 1 = tc1 R gb db m := by
  unfold topComb tc1
  rw [show update (1 : Fin 8 → K) 7 1 = 1 by simp, homog_one (multiAffine_evalP hR),
    homog_update_seven, show update (1 : Fin 8 → K) 7 1 = 1 by simp,
    homog_one (multiAffine_evalP hR), homog_one (multiAffine_evalP hR)]
  simp only [evalP]
  ring

omit [Infinite K] in
theorem topComb_mul (gb db : K) (w n d : Fin 8 → K) (hw : w 7 = 1) :
    topComb R gb db (fun j ↦ w j * n j) (fun j ↦ w j * d j) = (∏ j, w j) * topComb R gb db n d := by
  have e : ∀ (m : Fin 8 → K) (x : K), update (fun j ↦ w j * m j) 7 x = fun j ↦ w j * update m 7 x j := by
    intro m x; funext j
    by_cases hj : j = 7
    · subst hj; simp [hw]
    · simp [update_of_ne hj]
  unfold topComb
  rw [e n 1, e d 0, e n 0, e d 1, homog_mul, homog_mul]
  ring

omit [Infinite K] in
theorem topComb_slot (hR : PolyMA R) (gb db : K) (n : Fin 8 → K) {s : Fin 8} (hs : s ≠ 7) :
    topComb R gb db (update n s 1) (update 1 s 0) =
      tc1 R gb db (update n s 1) - tc1 R gb db (update n s 0) := by
  rw [topComb_update gb db _ _ hs]
  simp only [update_self, update_idem, show update (1 : Fin 8 → K) s 1 = 1 by simp,
    topComb_ones hR]
  ring

/-- **The non-lower contributions on a fibre** (`κ_c = −t_c λ_c`). -/
theorem topComb_fibre (hR : PolyMA R) {a : Fin 3 → K} {ξ : Fin 11 → K} {t α : Fin 4 → K}
    (hb : ∀ ℓ, (aeval (dataLine a ξ) (lowerB (evalP R) ℓ)).coeff 1 = -(t ℓ * α ℓ))
    (hα : ∀ ℓ, (aeval (dataLine a ξ) (lowerA (evalP R) ℓ)).coeff 1 = α ℓ) (gb db : K)
    (i k : Fin 4) :
    topComb R gb db (update (exN R a ξ 0 i) (slot4 k) 1) (update (exD R a ξ 1 i) (slot4 k) 0) =
      (∏ k', α (triIdx i k')) * ecoef R gb db (a 1) (a 2) (t ∘ triIdx i) k := by
  set w : Fin 8 → K := ![1, 1, 1, 1, α (triIdx i 0), α (triIdx i 1), α (triIdx i 2), 1]
  have e1 : exN R a ξ 0 i = fun j ↦ w j * piPt (a 1) (a 2) (t ∘ triIdx i) 0 j := by
    funext j; fin_cases i <;> fin_cases j <;> simp [w, exN, piPt, triIdx, hb] <;> ring
  have e2 : exD R a ξ 1 i = fun j ↦ w j * (1 : Fin 8 → K) j := by
    funext j; fin_cases i <;> fin_cases j <;> simp [w, exD, triIdx, hα]
  have hs : slot4 k ≠ 7 := by fin_cases k <;> decide
  have hws : w (slot4 k) = 1 := by fin_cases k <;> rfl
  have e3 : ∀ (m : Fin 8 → K) (x : K), update (fun j ↦ w j * m j) (slot4 k) x =
      fun j ↦ w j * update m (slot4 k) x j := by
    intro m x; funext j
    by_cases hj : j = slot4 k
    · subst hj; simp [hws]
    · simp [update_of_ne hj]
  rw [e1, e2, e3, e3, topComb_mul gb db w _ _ rfl, topComb_slot hR gb db _ hs,
    show (∏ j, w j) = ∏ k', α (triIdx i k') by simp [w, Fin.prod_univ_eight, Fin.prod_univ_three]]
  rfl

/-! ## Theorem 40 Steps 1, 2: the `ε⁷` identity on a fibre -/

omit [Infinite K] in
private theorem coeff_one_mul' (p q : Polynomial K) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]

omit [Infinite K] in
private theorem coeff_one_cross (p0 pj q0 qj : Polynomial K) :
    (p0 * qj - pj * q0).coeff 1 = p0.coeff 0 * qj.coeff 1 + p0.coeff 1 * qj.coeff 0 -
      (pj.coeff 0 * q0.coeff 1 + pj.coeff 1 * q0.coeff 0) := by
  rw [Polynomial.coeff_sub, coeff_one_mul', coeff_one_mul']

omit [Infinite K] in
theorem lineCross_eq (a : Fin 3 → K) (ξ : Fin 11 → K) (i j : Fin 4) :
    lineCross R a ξ i j = lineB R a ξ i * lineA R a ξ j - lineB R a ξ j * lineA R a ξ i := by
  delta lineCross; rfl

set_option maxRecDepth 8000 in
/-- **Theorem 40, Steps 1 and 2 at a fibre point with all `λ_c ≠ 0`**: with the rigid-exit
relation `γ̄·R = δ̄·∂₇R` on `(a₁; a₂, a₂, a₂; Y; 0)`, GA gives
`∏λ·∏λ·(∂₇R(P⁰)·w_j − ∂₇R(Pʲ)·w_0) = 0`, `Pˡ = (a₁; a₂, a₂, a₂; t ∘ triIdx l; 0)`. -/
theorem eps7_fibre (hR : PolyMA R) (hα : TypeAlpha R) (hG : GenericAgree (evalP R))
    {a : Fin 3 → K} {gb db : K}
    (hRE : ∀ Y : Fin 3 → K,
      gb * eval (piPt (a 1) (a 2) Y 0) R = db * eval (piPt (a 1) (a 2) Y 0) (pderiv 7 R))
    {ξ : Fin 11 → K} {t α : Fin 4 → K}
    (hb : ∀ ℓ, (aeval (dataLine a ξ) (lowerB (evalP R) ℓ)).coeff 1 = -(t ℓ * α ℓ))
    (hαc : ∀ ℓ, (aeval (dataLine a ξ) (lowerA (evalP R) ℓ)).coeff 1 = α ℓ) (j : Fin 4) :
    (∏ k, α (triIdx 0 k)) * (∏ k, α (triIdx j k)) *
      (eval (piPt (a 1) (a 2) (t ∘ triIdx 0) 0) (pderiv 7 R) * wz R gb db a t ξ j -
        eval (piPt (a 1) (a 2) (t ∘ triIdx j) 0) (pderiv 7 R) * wz R gb db a t ξ 0) = 0 := by
  have h7 : (lineCross R a ξ 0 j).coeff 1 = 0 := by
    rw [← coeff_seven_aeval_dataLine_crossPoly hR hα,
      O2ConjSInfra.crossPoly_eq_zero_of_genericAgree hR hG, map_zero, Polynomial.coeff_zero]
  rw [lineCross_eq] at h7
  replace h7 := (coeff_one_cross _ _ _ _).symm.trans h7
  have hB0 : ∀ l, (lineB R a ξ l).coeff 0 =
      (∏ k, α (triIdx l k)) * eval (piPt (a 1) (a 2) (t ∘ triIdx l) 0) R := fun l ↦ by
    rw [← evalZero_apply (K := K), evalZero_lineB, homog_exit_fibre hb hαc, homog_top01 hR]
  have hA0 : ∀ l, (lineA R a ξ l).coeff 0 =
      (∏ k, α (triIdx l k)) * eval (piPt (a 1) (a 2) (t ∘ triIdx l) 0) (pderiv 7 R) := fun l ↦ by
    rw [← evalZero_apply (K := K), evalZero_lineA, homog_exit_fibre hb hαc, homog_top10 hR]
  have hW : ∀ l, db * (lineA R a ξ l).coeff 1 - gb * (lineB R a ξ l).coeff 1 =
      (∏ k, α (triIdx l k)) * wz R gb db a t ξ l := fun l ↦ by
    rw [lineComb_coeff_one hR hRE, wz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [topComb_fibre hR hb hαc]
    ring
  have hB00 := hB0 0
  have hB0j := hB0 j
  have hA00 := hA0 0
  have hA0j := hA0 j
  have hW0 := hW 0
  have hWj := hW j
  have hR0 := hRE (t ∘ triIdx 0)
  have hRj := hRE (t ∘ triIdx j)
  linear_combination gb * h7 - gb * (lineA R a ξ j).coeff 1 * hB00 -
      gb * (lineB R a ξ 0).coeff 1 * hA0j + gb * (lineA R a ξ 0).coeff 1 * hB0j +
      gb * (lineB R a ξ j).coeff 1 * hA00 -
      (∏ k, α (triIdx 0 k)) * (lineA R a ξ j).coeff 1 * hR0 +
      (∏ k, α (triIdx j k)) * (lineA R a ξ 0).coeff 1 * hRj -
      (∏ k, α (triIdx 0 k)) * eval (piPt (a 1) (a 2) (t ∘ triIdx 0) 0) (pderiv 7 R) * hWj +
      (∏ k, α (triIdx j k)) * eval (piPt (a 1) (a 2) (t ∘ triIdx j) 0) (pderiv 7 R) * hW0

/-! ## Theorem 40 Step 2: from fibre points with `λ ≠ 0` to the whole fibre -/

omit [Infinite K] in
private theorem dotv_add_smul (v ξ₀ ξ₁ : Fin 11 → K) (s : K) :
    dotv v (ξ₀ + s • ξ₁) = dotv v ξ₀ + s * dotv v ξ₁ := by
  simp only [dotv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

omit [Infinite K] in
private theorem wz_add_smul (gb db : K) (a : Fin 3 → K) (t : Fin 4 → K) (ξ₀ ξ₁ : Fin 11 → K)
    (s : K) (l : Fin 4) :
    wz R gb db a t (ξ₀ + s • ξ₁) l = wz R gb db a t ξ₀ l + s * wz R gb db a t ξ₁ l := by
  simp only [wz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Theorem 40, Steps 1 and 2** (`docs/conjectures/o2-conjS-gaps.md` §4.2): at a level point `a`
in sub-case (A) with the rigid-exit relation `γ̄·R = δ̄·∂₇R` on `(a₁; a₂, a₂, a₂; Y; 0)`, there is a
nonzero `D(t)` such that for every `t` off `D = 0` and every `ξ` in the fibre
`F_t = {ξ : f_c(ξ; t_c) = 0 ∀ c}` (no condition `λ_c(ξ) ≠ 0`):
`∂₇R(P⁰)·w_j(ξ) = ∂₇R(Pʲ)·w_0(ξ)` for all `j`, with `Pˡ = (a₁; a₂, a₂, a₂; t ∘ triIdx l; 0)` and
`w_l` the cleared first-order top of upper cube `l` (`wz`). -/
theorem thm40_fibre (hR : PolyMA R) (hα : TypeAlpha R) (hG : GenericAgree (evalP R))
    {a : Fin 3 → K} (hA : (exitPar R a).SubA) {gb db : K}
    (hRE : ∀ Y : Fin 3 → K,
      gb * eval (piPt (a 1) (a 2) Y 0) R = db * eval (piPt (a 1) (a 2) Y 0) (pderiv 7 R)) :
    ∃ D : MvPolynomial (Fin 4) K, D ≠ 0 ∧ ∀ t : Fin 4 → K, eval t D ≠ 0 →
      ∀ ξ : Fin 11 → K, (∀ c, dotv ((exitPar R a).row (t c) c) ξ = 0) → ∀ j : Fin 4,
        eval (piPt (a 1) (a 2) (t ∘ triIdx 0) 0) (pderiv 7 R) * wz R gb db a t ξ j =
          eval (piPt (a 1) (a 2) (t ∘ triIdx j) 0) (pderiv 7 R) * wz R gb db a t ξ 0 := by
  obtain ⟨D, hD, hfib⟩ := exitsIndep (exitPar R a) hA
  refine ⟨D, hD, fun t ht ξ₀ hξ₀ j ↦ ?_⟩
  -- the identity at fibre points with all `λ_c ≠ 0`
  have good : ∀ ξ : Fin 11 → K, (∀ c, dotv ((exitPar R a).row (t c) c) ξ = 0) →
      (∀ c, dotv ((exitPar R a).lam c) ξ ≠ 0) →
      eval (piPt (a 1) (a 2) (t ∘ triIdx 0) 0) (pderiv 7 R) * wz R gb db a t ξ j -
        eval (piPt (a 1) (a 2) (t ∘ triIdx j) 0) (pderiv 7 R) * wz R gb db a t ξ 0 = 0 := by
    intro ξ h0 h1
    set α : Fin 4 → K := fun c ↦ dotv ((exitPar R a).lam c) ξ
    have hαc : ∀ ℓ, (aeval (dataLine a ξ) (lowerA (evalP R) ℓ)).coeff 1 = α ℓ :=
      coeff_one_lowerA_eq hR hα a ξ
    have hb : ∀ ℓ, (aeval (dataLine a ξ) (lowerB (evalP R) ℓ)).coeff 1 = -(t ℓ * α ℓ) := by
      intro ℓ
      rw [coeff_one_lowerB_eq hR hα]
      have := h0 ℓ
      rw [ExitParams.row, dotv_exFace_affine] at this
      simp only [α, ExitParams.lam]
      linear_combination this
    have he := eps7_fibre hR hα hG hRE hb hαc j
    have hne : (∏ k, α (triIdx 0 k)) * (∏ k, α (triIdx j k)) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ h1 _)
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ h1 _)
    exact (mul_eq_zero.mp he).resolve_left hne
  obtain ⟨ξ₁, h1, hα1⟩ := hfib t ht
  classical
  set S : Finset K := Finset.univ.image fun c : Fin 4 ↦
    -dotv ((exitPar R a).lam c) ξ₀ / dotv ((exitPar R a).lam c) ξ₁
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset S
  have hξs : ∀ c, dotv ((exitPar R a).row (t c) c) (ξ₀ + s • ξ₁) = 0 := fun c ↦ by
    rw [dotv_add_smul, hξ₀ c, h1 c]; ring
  have hαs : ∀ c, dotv ((exitPar R a).lam c) (ξ₀ + s • ξ₁) ≠ 0 := fun c h ↦ by
    rw [dotv_add_smul] at h
    apply hs
    refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
    field_simp [hα1 c]
    linear_combination -h
  have g1 := good ξ₁ h1 hα1
  have gs := good _ hξs hαs
  rw [wz_add_smul, wz_add_smul] at gs
  linear_combination gs - s * g1

/-! ## The rigid exit at a level point, and the assembly -/

omit [Infinite K] in
private theorem eval_vars01 {γ : MvPolynomial (Fin 8) K} (hγ : ∀ v ∈ γ.vars, v = 0 ∨ v = 1)
    {x y : Fin 8 → K} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : eval x γ = eval y γ := by
  refine hom_congr_vars (RingHom.ext fun r ↦ by simp) (fun i hi _ ↦ ?_) rfl
  rcases hγ i hi with rfl | rfl <;> simp [h0, h1]

omit [Infinite K] in
private theorem piPt_comp_piOne (a1 a2 : K) (Y : Fin 3 → K) (y : K) :
    piPt a1 a2 Y y ∘ piOne = piPt a1 a2 Y y := by
  funext k; fin_cases k <;> rfl

/-- **The rigid exit at a level point**: from `(γX₇ + δ) ∣ R|_{Π₁}` (Lemma 14.1), at `(a₁, a₂)`
with `γ̄ = γ(a₁, a₂) ≠ 0`, `γ̄·R = δ̄·∂₇R` on `(a₁; a₂, a₂, a₂; Y; 0)`. -/
theorem rigidExit_of_dvd (hR : PolyMA R) {γ δ : MvPolynomial (Fin 8) K}
    (hγv : ∀ v ∈ γ.vars, v = 0 ∨ v = 1) (hδv : ∀ v ∈ δ.vars, v = 0 ∨ v = 1)
    (hdvd : (γ * X 7 + δ) ∣ rename piOne R) {a1 a2 : K} (hγa : eval (piPt a1 a2 0 0) γ ≠ 0)
    (Y : Fin 3 → K) :
    eval (piPt a1 a2 0 0) γ * eval (piPt a1 a2 Y 0) R =
      eval (piPt a1 a2 0 0) δ * eval (piPt a1 a2 Y 0) (pderiv 7 R) := by
  obtain ⟨P', hP'⟩ := hdvd
  have hval : ∀ y : K, eval (piPt a1 a2 Y y) R = (eval (piPt a1 a2 0 0) γ * y +
      eval (piPt a1 a2 0 0) δ) * eval (piPt a1 a2 Y y) P' := by
    intro y
    have := congrArg (MvPolynomial.eval (piPt a1 a2 Y y)) hP'
    rw [eval_rename, piPt_comp_piOne, map_mul, map_add, map_mul, eval_X] at this
    have h7 : piPt a1 a2 Y y 7 = y := by simp [piPt]
    rw [this, eval_vars01 hγv (x := piPt a1 a2 Y y) (y := piPt a1 a2 0 0) (by simp [piPt]) (by simp [piPt]),
      eval_vars01 hδv (x := piPt a1 a2 Y y) (y := piPt a1 a2 0 0) (by simp [piPt]) (by simp [piPt]), h7]
  have haff : ∀ y : K, eval (piPt a1 a2 Y y) R =
      y * eval (piPt a1 a2 Y 0) (pderiv 7 R) + eval (piPt a1 a2 Y 0) (zs 7 R) := fun y ↦ by
    rw [piPt_update a1 a2 Y y, O2ConjSInfra.eval_update_seven hR]
  have h0 := hval (-eval (piPt a1 a2 0 0) δ / eval (piPt a1 a2 0 0) γ)
  have hroot : eval (piPt a1 a2 0 0) γ * (-eval (piPt a1 a2 0 0) δ / eval (piPt a1 a2 0 0) γ) +
      eval (piPt a1 a2 0 0) δ = 0 := by
    rw [mul_div_cancel₀ _ hγa]; ring
  rw [hroot, zero_mul, haff] at h0
  have hz := haff 0
  rw [zero_mul, zero_add] at hz
  rw [hz]
  have h1 := congrArg (fun z ↦ eval (piPt a1 a2 0 0) γ * z) h0
  simp only [mul_add, mul_zero] at h1
  rw [← mul_assoc, mul_div_cancel₀ _ hγa] at h1
  linear_combination h1

/-- **Theorem 40, the algebraic part** [named, open]: Lemma 40.1, the cases (c), (d) and Step 3
of the paper (`o2-jet-tower.md` §40; explicit fibre vectors `o2-conjS-gaps.md` §4.3). A rule with
the rigid-exit factor of Lemma 14.1 whose first-order tops satisfy the fibre identities of Steps 1
and 2 (`thm40_fibre`) at every level point in sub-case (A) with `γ(a₁, a₂) ≠ 0` does not exist. -/
def Thm40Alg : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
    GenericAgree (evalP R) → OrderOne R → SubA R → rename piOne (pderiv 7 R) ≠ 0 →
    ∀ γ δ : MvPolynomial (Fin 8) K, (∀ v ∈ γ.vars, v = 0 ∨ v = 1) →
      (∀ v ∈ δ.vars, v = 0 ∨ v = 1) → γ ≠ 0 → (γ * X 7 + δ) ∣ rename piOne R →
      (∀ a : Fin 3 → K, (exitPar R a).SubA → eval (piPt (a 1) (a 2) 0 0) γ ≠ 0 →
        ∃ D : MvPolynomial (Fin 4) K, D ≠ 0 ∧ ∀ t : Fin 4 → K, eval t D ≠ 0 →
          ∀ ξ : Fin 11 → K, (∀ c, dotv ((exitPar R a).row (t c) c) ξ = 0) → ∀ j : Fin 4,
            eval (piPt (a 1) (a 2) (t ∘ triIdx 0) 0) (pderiv 7 R) *
                wz R (eval (piPt (a 1) (a 2) 0 0) γ) (eval (piPt (a 1) (a 2) 0 0) δ) a t ξ j =
              eval (piPt (a 1) (a 2) (t ∘ triIdx j) 0) (pderiv 7 R) *
                wz R (eval (piPt (a 1) (a 2) 0 0) γ) (eval (piPt (a 1) (a 2) 0 0) δ) a t ξ 0) →
      False

/-- **Theorem 40 from its algebraic part** (any infinite field): Lemma 14.1 (strong form) and
Steps 1, 2 (`thm40_fibre`) are proved. -/
theorem thm40_of_alg (h : Thm40Alg (K := K)) : Thm40 (K := K) := by
  intro R hP hI hV hG hO hA hpiv
  obtain ⟨γ, δ, hγv, hδv, hγ0, hdvd⟩ := lemma14_1_strong hP hG hO hA hpiv
  exact h R hP hI hV hG hO hA hpiv γ δ hγv hδv hγ0 hdvd fun a haA hγa ↦
    thm40_fibre hP hO.1 hG haA (rigidExit_of_dvd hP hγv hδv hdvd hγa)

end

/-- **`S1NoA` from the algebraic part of Theorem 40** (characteristic zero). -/
theorem s1NoA_of_thm40Alg {K : Type*} [Field K] [CharZero K] (h : Thm40Alg (K := K)) :
    S1NoA (K := K) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  exact s1NoA_of_thm40 (thm40_of_alg h)

end IntegrableSystems.CubeType.O2ConjS1
