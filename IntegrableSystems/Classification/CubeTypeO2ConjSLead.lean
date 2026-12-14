module

public import IntegrableSystems.Classification.CubeTypeO2PairTower

/-!
# Leading terms of pair towers (O2F-24, O2F-25)

Plan `docs/formalization/o2-conjS-tickets.md` §3; jet tower `docs/conjectures/o2-jet-tower.md`.

* `crossPolyV2_smul`: `crossPolyV2` is bihomogeneous of degree `(6, 2)` in the two tables.
* `pairTower_leading` (below): the leading homogeneous components of a pair with a vanishing tower
  have vanishing cross polynomials.

Not claimed: any consistency or classification statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjSInfra

open Function Finset MvPolynomial O2Thm5Segre O2PairTable

noncomputable section

variable {A : Type*} [CommRing A]

private theorem homogV_smul_table (V : Finset (Fin 8) → A) (b : A) (n d : Fin 8 → MvPolynomial (Fin 11) A) :
    homogV (fun S ↦ b * V S) n d = C b * homogV V n d := by
  simp only [homogV, Finset.mul_sum, map_mul]
  exact Finset.sum_congr rfl fun S _ ↦ by ring

private theorem homogV_smul_slots (V : Finset (Fin 8) → A) (s : Fin 8 → MvPolynomial (Fin 11) A)
    (n d : Fin 8 → MvPolynomial (Fin 11) A) :
    homogV V (fun j ↦ s j * n j) (fun j ↦ s j * d j) = (∏ j, s j) * homogV V n d := by
  simp only [homogV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : ∀ j, s j * d j - s j * n j = s j * (d j - n j) := fun j ↦ by ring
  simp only [h1, Finset.prod_mul_distrib]
  have h2 := Finset.prod_mul_prod_compl S s
  calc _ = ((∏ j ∈ S, s j) * ∏ j ∈ Sᶜ, s j) * (C (V S) * ((∏ j ∈ S, n j) * ∏ j ∈ Sᶜ, (d j - n j))) := by ring
    _ = _ := by rw [h2]

variable (Vlo Vup : Finset (Fin 8) → A) (a b : A)

private theorem lowerBV_smul (ℓ : Fin 4) :
    lowerBV (fun S ↦ a * Vlo S) ℓ = C a * lowerBV Vlo ℓ := homogV_smul_table _ _ _ _

private theorem lowerAV_smul (ℓ : Fin 4) :
    lowerAV (fun S ↦ a * Vlo S) ℓ = C a * lowerAV Vlo ℓ := by
  rw [lowerAV, lowerAV, homogV_smul_table, lowerBV_smul]; ring

/-- The slot scaling vector: `a` on the three lower-value slots. -/
private def slotScale : Fin 8 → MvPolynomial (Fin 11) A := ![1, 1, 1, 1, C a, C a, C a, 1]

private theorem prod_slotScale : ∏ j, slotScale (A := A) a j = C (a ^ 3) := by
  simp [slotScale, Fin.prod_univ_eight, map_pow]; ring

private theorem upperBV2_smul (i : Fin 4) :
    upperBV2 (fun S ↦ a * Vlo S) (fun S ↦ b * Vup S) i = C (a ^ 3 * b) * upperBV2 Vlo Vup i := by
  have h : upperBV2 (fun S ↦ a * Vlo S) (fun S ↦ b * Vup S) i =
      homogV (fun S ↦ b * Vup S) (fun j ↦ slotScale a j * upperNV Vlo 0 i j)
        (fun j ↦ slotScale a j * upperDV Vlo 1 i j) := by
    rw [upperBV2]; congr 1 <;> funext j <;> fin_cases i <;> fin_cases j <;>
      simp [slotScale, upperNV, upperDV, lowerBV_smul, lowerAV_smul]
  rw [h, homogV_smul_slots, prod_slotScale, homogV_smul_table, upperBV2, map_mul]; ring

private theorem upperAV2_smul (i : Fin 4) :
    upperAV2 (fun S ↦ a * Vlo S) (fun S ↦ b * Vup S) i = C (a ^ 3 * b) * upperAV2 Vlo Vup i := by
  have h : upperAV2 (fun S ↦ a * Vlo S) (fun S ↦ b * Vup S) i =
      homogV (fun S ↦ b * Vup S) (fun j ↦ slotScale a j * upperNV Vlo 1 i j)
        (fun j ↦ slotScale a j * upperDV Vlo 0 i j) := by
    rw [upperAV2]; congr 1 <;> funext j <;> fin_cases i <;> fin_cases j <;>
      simp [slotScale, upperNV, upperDV, lowerBV_smul, lowerAV_smul]
  rw [h, homogV_smul_slots, prod_slotScale, homogV_smul_table, upperAV2, map_mul]; ring

/-- **O2F-24.** `crossPolyV2` is bihomogeneous of degree `(6, 2)` in the two tables. -/
theorem crossPolyV2_smul (i j : Fin 4) :
    crossPolyV2 (fun S ↦ a * Vlo S) (fun S ↦ b * Vup S) i j =
      C (a ^ 6 * b ^ 2) * crossPolyV2 Vlo Vup i j := by
  simp only [crossPolyV2, upperBV2_smul, upperAV2_smul]
  have : (C (a ^ 6 * b ^ 2) : MvPolynomial (Fin 11) A) = C (a ^ 3 * b) * C (a ^ 3 * b) := by
    rw [← map_mul]; congr 1; ring
  rw [this]; ring

end

/-! ## O2F-25: the leading pair -/

section Leading

variable {K : Type*} [Field K]

/-- The vertex table of a polynomial: `S ↦ P(1_S)`. -/
def tbl (P : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) : K := eval (boolVec S) P

private theorem aeval_line_homogeneous (b : Fin 8 → K) (k : ℕ) (Q : MvPolynomial (Fin 8) K)
    (hQ : Q.IsHomogeneous k) :
    aeval (fun v ↦ Polynomial.C (b v) * Polynomial.X) Q =
      Polynomial.C (eval b Q) * Polynomial.X ^ k := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  simp only [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : (∑ i ∈ d.support, d i) = k := by
    have := hQ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [aeval_monomial, eval_monomial, Polynomial.algebraMap_eq, map_mul, map_prod, map_pow,
    Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem coeff_linePoly_zero (P : MvPolynomial (Fin 8) K) (b : Fin 8 → K) (k : ℕ) :
    (O2Thm5Segre.linePoly P 0 b).coeff k = eval b (homogeneousComponent k P) := by
  have e : O2Thm5Segre.linePoly P 0 b = aeval (fun v ↦ Polynomial.C (b v) * Polynomial.X) P := by
    simp [O2Thm5Segre.linePoly]
  rw [e]
  conv_lhs => rw [← sum_homogeneousComponent P]
  simp only [map_sum, Polynomial.finsetSum_coeff]
  have h : ∀ i, (aeval (fun v ↦ Polynomial.C (b v) * Polynomial.X) (homogeneousComponent i P)).coeff k
      = if i = k then eval b (homogeneousComponent i P) else 0 := fun i ↦ by
    rw [aeval_line_homogeneous b i _ (homogeneousComponent_isHomogeneous i P),
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hik : i = k
    · simp [hik]
    · simp [hik, Ne.symm hik]
  simp only [h]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · have : homogeneousComponent k P = 0 := by
      refine homogeneousComponent_eq_zero k P ?_
      simpa using hk
    simp [this]

private theorem coeff_vTab_zero (P : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) (k : ℕ) :
    (O2Thm5Segre.vTab P 0 S).coeff k = eval (boolVec S) (homogeneousComponent (k + 1) P) := by
  rw [O2Thm5Segre.vTab, Polynomial.coeff_divX, coeff_linePoly_zero]

/-- A vertex table of a polynomial whose components below `m` vanish is `X^(m-1)` times a table
whose value at `0` is the table of the component `m`. -/
private theorem vTab_factor (P : MvPolynomial (Fin 8) K) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ k < m, homogeneousComponent k P = 0) :
    ∃ q : Finset (Fin 8) → Polynomial K,
      (∀ S, O2Thm5Segre.vTab P 0 S = Polynomial.X ^ (m - 1) * q S) ∧
      ∀ S, (q S).eval 0 = tbl (homogeneousComponent m P) S := by
  have hd : ∀ S, Polynomial.X ^ (m - 1) ∣ O2Thm5Segre.vTab P 0 S := fun S ↦ by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd'
    rw [coeff_vTab_zero, hm (d + 1) (by omega)]
    simp
  choose q hq using hd
  refine ⟨q, hq, fun S ↦ ?_⟩
  have h := congrArg (fun p ↦ p.coeff (m - 1)) (hq S)
  simp only [Polynomial.coeff_X_pow_mul'] at h
  rw [coeff_vTab_zero, show m - 1 + 1 = m by omega] at h
  rw [← Polynomial.coeff_zero_eq_eval_zero, tbl, h]
  simp

/-- **O2F-25.** The leading homogeneous components of a pair with vanishing tower have vanishing
cross polynomials. (`1 ≤ m`, `1 ≤ n` are needed: for `m = 0` the component is a constant, and the
tower sees `P - P(0)`.) -/
theorem pairTower_leading {Plo Pup : MvPolynomial (Fin 8) K} {m n : ℕ} (_hlo : PolyMA Plo)
    (_hup : PolyMA Pup) (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    (hm : ∀ k < m, homogeneousComponent k Plo = 0) (hn : ∀ k < n, homogeneousComponent k Pup = 0)
    (hT : O2PairTower.PairTower Plo Pup) (j : Fin 4) :
    crossPolyV2 (tbl (homogeneousComponent m Plo)) (tbl (homogeneousComponent n Pup)) 0 j = 0 := by
  obtain ⟨ql, hql, hql0⟩ := vTab_factor Plo hm1 hm
  obtain ⟨qu, hqu, hqu0⟩ := vTab_factor Pup hn1 hn
  have h := hT j
  have e1 : O2Thm5Segre.vTab Plo 0 = fun S ↦ Polynomial.X ^ (m - 1) * ql S := funext hql
  have e2 : O2Thm5Segre.vTab Pup 0 = fun S ↦ Polynomial.X ^ (n - 1) * qu S := funext hqu
  rw [e1, e2, crossPolyV2_smul] at h
  have hne : (MvPolynomial.C (((Polynomial.X : Polynomial K) ^ (m - 1)) ^ 6 *
      ((Polynomial.X : Polynomial K) ^ (n - 1)) ^ 2) : MvPolynomial (Fin 11) (Polynomial K)) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero))
      (pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero))
  have h0 := (mul_eq_zero.mp h).resolve_left hne
  have h1 := congrArg (MvPolynomial.map (Polynomial.evalRingHom (0 : K))) h0
  rw [O2PairTable.map_crossPolyV2, map_zero] at h1
  convert h1 using 2
  · funext S; exact (hql0 S).symm
  · funext S; exact (hqu0 S).symm

end Leading

end IntegrableSystems.CubeType.O2ConjSInfra
