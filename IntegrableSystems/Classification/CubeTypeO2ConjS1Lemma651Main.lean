module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lemma651Gauss
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Pair

/-!
# S1.8: Lemma 65.1 (1), the exit is `ψ(a₁)` (O2F-83b, `Lemma65_1a`)

Ticket `docs/formalization/o2-conjS-S18-tickets.md` §2 (83b). Jet tower
`docs/conjectures/o2-jet-tower.md` Lemma 59.1 (1), Lemma 65.1 (1).

Proof, in the paper's order.
1. `e` is free of `a₀` (`pderiv_zero_eN_eD_of_zup`, O2F-76).
2. Pick `j ∈ {4, 5}` with `H_j = lgrad R j ≢ 0` (not sub-case (C)). `λ_j` vanishes on `Ψ`, so
   `M̂ = eD(a₀, a₁)·a₂ + eN(a₀, a₁)` divides `λ_j` (`mHat_dvd`, Gauss).
3. `H_j = (y·eD + eN)·λ_j` is affine in `a₂` (`lgrad_degreeOf_two_le`) and `λ_j` has `a₂`-degree
   `≥ 1`, so `eD`, `eN` are free of `a₂`: `e = ψ(a₁)`.
4. `H_j` is affine in `a₀` (multiaffinity) and `M̂ = eD(a₀)a₂ + eN(a₀)` divides `λ_j`, so `eD`, `eN`
   have degree `≤ 1`: `ψ` is a Möbius map or a constant.

* **`lemma65_1a`** (characteristic zero): `Lemma65_1a`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

/-! ## Degree helpers -/

private theorem pos_degreeOf_of_pderiv_ne_zero {σ : Type*} (i : σ) {f : MvPolynomial σ K}
    (h : pderiv i f ≠ 0) : 0 < degreeOf i f :=
  lt_of_le_of_lt (Nat.zero_le _) (degreeOf_pderiv_lt i h)

private theorem pderiv_eq_zero_of_degreeOf_eq_zero {σ : Type*} (i : σ) {f : MvPolynomial σ K}
    (h : degreeOf i f = 0) : pderiv i f = 0 := by
  by_contra hne; have := pos_degreeOf_of_pderiv_ne_zero i hne; omega

private theorem degreeOf_pderiv_le' {σ : Type*} [DecidableEq σ] (i j : σ) (f : MvPolynomial σ K) :
    degreeOf i (pderiv j f) ≤ degreeOf i f := by
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hm' : m + Finsupp.single j 1 ∈ f.support := mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have := monomial_le_degreeOf i hm'
  simp only [Finsupp.coe_add, Pi.add_apply] at this
  omega

private theorem coeff_eq_zero_of_pderiv_eq_zero [CharZero K] {σ : Type*} [DecidableEq σ] {i : σ}
    {p : MvPolynomial σ K} (h : pderiv i p = 0) {m : σ →₀ ℕ} (hm : m i ≠ 0) : p.coeff m = 0 := by
  set m' := m - Finsupp.single i 1
  have e : m' + Finsupp.single i 1 = m := by
    ext k; simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    split_ifs with hk
    · subst hk; omega
    · omega
  have h1 := congrArg (fun q ↦ q.coeff m') h
  simp only [coeff_pderiv, e] at h1
  have h0 : (0 : MvPolynomial σ K).coeff m' = 0 := rfl
  rw [h0] at h1
  exact (mul_eq_zero.mp h1).resolve_right (Nat.cast_add_one_ne_zero _)

private theorem degreeOf_eq_zero_of_pderiv_eq_zero [CharZero K] {σ : Type*} [DecidableEq σ] {i : σ}
    {p : MvPolynomial σ K} (h : pderiv i p = 0) : degreeOf i p = 0 := by
  refine Nat.eq_zero_of_le_zero ((degreeOf_le_iff).mpr fun m hm ↦ ?_)
  by_contra hc
  exact (mem_support_iff.mp hm) (coeff_eq_zero_of_pderiv_eq_zero h (by omega))

/-- A polynomial in `a₀, a₁, a₂` free of `a₀`, `a₂`, of degree `≤ 1` in `a₁`, is `a + b·a₁`. -/
private theorem eq_linear_X1 [CharZero K] {p : R3} (h0 : pderiv 0 p = 0) (h2 : pderiv 2 p = 0)
    (h1 : degreeOf 1 p ≤ 1) :
    p = C (p.coeff 0) + C (p.coeff (Finsupp.single 1 1)) * X 1 := by
  ext m
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
  by_cases hm0 : m 0 = 0
  · by_cases hm2 : m 2 = 0
    · by_cases hm1 : m 1 = 0
      · have : m = 0 := by ext k; fin_cases k <;> simp_all
        subst this; simp
      · by_cases hp : p.coeff m = 0
        · have hm1' : m ≠ 0 := fun h ↦ hm1 (by simp [h])
          have : m ≠ Finsupp.single 1 1 → p.coeff m = 0 := fun _ ↦ hp
          rw [hp]
          by_cases hs : Finsupp.single 1 1 = m
          · subst hs; simp_all
          · simp [hs, Ne.symm hm1']
        · have hle := monomial_le_degreeOf 1 (mem_support_iff.mpr hp)
          have hm11 : m 1 = 1 := by omega
          have : m = Finsupp.single 1 1 := by
            ext k; fin_cases k <;> simp_all
          subst this
          simp
          all_goals (intro h; exact absurd h.symm (Finsupp.single_ne_zero.mpr one_ne_zero))
    · rw [coeff_eq_zero_of_pderiv_eq_zero h2 hm2]
      have hne0 : (0 : Fin 3 →₀ ℕ) ≠ m := fun h ↦ hm2 (by simp [← h])
      have hne1 : Finsupp.single (1 : Fin 3) 1 ≠ m := fun h ↦ hm2 (by simp [← h])
      simp [hne0, hne1]
  · rw [coeff_eq_zero_of_pderiv_eq_zero h0 hm0]
    have hne0 : (0 : Fin 3 →₀ ℕ) ≠ m := fun h ↦ hm0 (by simp [← h])
    have hne1 : Finsupp.single (1 : Fin 3) 1 ≠ m := fun h ↦ hm0 (by simp [← h])
    simp [hne0, hne1]

/-! ## Lemma 65.1 (1) -/

private theorem pderiv_rename_cyc3_two {p : R3} (h : pderiv 0 p = 0) :
    pderiv 2 (rename cyc3 p) = 0 := by
  have e := pderiv_rename (R := K) (f := cyc3) (by decide : Function.Injective cyc3) 0 p
  rw [show cyc3 0 = 2 from rfl, h, map_zero] at e
  exact e

/-- **O2F-83b. Lemma 65.1 (1)**: at `Z_up = {1, …, 6}` the exit is `ψ(a₁)`, a Möbius map or a
constant (characteristic zero). -/
theorem lemma65_1a [CharZero K] : Lemma65_1a (K := K) := by
  intro R hR _ _ _ hord hC E hD hZ
  have hα : TypeAlpha R := hord.1
  obtain ⟨hN0, hD0⟩ := pderiv_zero_eN_eD_of_zup E hD hC (hZ 4 (by decide)) (hZ 5 (by decide))
  -- step 2: a nonzero `H_j`, `j ∈ {4, 5}`
  obtain ⟨j, hj, hHj⟩ : ∃ j : Fin 8, j ∈ ({4, 5} : Finset (Fin 8)) ∧ lgrad R j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hC ⟨hcon 4 (by decide), hcon 5 (by decide)⟩
  have hjZ : j ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; omega
  have hj456 : j ∈ ({4, 5, 6} : Finset (Fin 8)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; omega
  have hlin : E.lin ≠ 0 := by
    intro h; apply hHj; rw [E.grad j]; show E.lin * _ = 0; rw [h, zero_mul]
  have hlam : E.lam j ≠ 0 := by
    intro h; apply hHj; rw [E.grad j, h, map_zero, mul_zero]
  have hgrad : lgrad R j = E.lin * rename Fin.castSucc (E.lam j) := E.grad j
  -- the Gauss step
  have hdvd : mHat E.eN E.eD ∣ E.lam j := by
    refine mHat_dvd E.cop hD _ ?_
    have := hZ j hjZ
    simpa [ExitData.ZUp, ExitData.upPt, ExitData.exit] using this
  obtain ⟨S, hS⟩ := hdvd
  have hS0 : S ≠ 0 := by rintro rfl; rw [mul_zero] at hS; exact hlam hS
  have hcD : rename cyc3 E.eD ≠ 0 := fun h ↦
    hD (rename_injective _ (by decide : Function.Injective cyc3) (by rw [h, map_zero]))
  have hM0 : mHat E.eN E.eD ≠ 0 := by
    intro h; have := congrArg (pderiv 2) h
    rw [mHat, map_add, Derivation.leibniz, pderiv_rename_cyc3_two hD0, pderiv_rename_cyc3_two hN0,
      pderiv_X_self, map_zero] at this
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at this
    exact hcD this
  -- step 3: `eD`, `eN` free of `a₂`
  have hdeg2 := lgrad_degreeOf_two_le hR hα j hj456
  have hren : ∀ p : R3, degreeOf (2 : Fin 4) (rename Fin.castSucc p) = degreeOf 2 p := fun p ↦
    degreeOf_rename_of_injective (Fin.castSucc_injective 3) 2
  have hlamdeg : 1 ≤ degreeOf 2 (E.lam j) := by
    rw [hS, degreeOf_mul_eq hM0 hS0]
    have : 0 < degreeOf 2 (mHat E.eN E.eD) := by
      refine pos_degreeOf_of_pderiv_ne_zero 2 ?_
      rw [mHat, map_add, Derivation.leibniz, pderiv_rename_cyc3_two hD0,
        pderiv_rename_cyc3_two hN0, pderiv_X_self]
      simpa using hcD
    omega
  have hlin2 : degreeOf (2 : Fin 4) E.lin = 0 := by
    rw [hgrad, degreeOf_mul_eq hlin (fun h ↦ hlam (rename_injective _ (Fin.castSucc_injective 3)
      (by rw [h, map_zero]))), hren] at hdeg2
    omega
  have hlin2' := pderiv_eq_zero_of_degreeOf_eq_zero _ hlin2
  rw [ExitData.lin, map_add, Derivation.leibniz, pderiv_X_of_ne (by decide),
    show (2 : Fin 4) = Fin.castSucc 2 from rfl, pderiv_castSucc_rename, pderiv_castSucc_rename]
    at hlin2'
  simp only [smul_eq_mul, mul_zero, add_zero] at hlin2'
  have hD2 : pderiv 2 E.eD = 0 := by
    have h3 := congrArg (pderiv (3 : Fin 4)) hlin2'
    rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_last_rename, pderiv_last_rename,
      map_zero] at h3
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h3
    exact rename_injective _ (Fin.castSucc_injective 3) (by rw [h3, map_zero])
  have hN2 : pderiv 2 E.eN = 0 := by
    rw [hD2, map_zero, mul_zero, zero_add] at hlin2'
    exact rename_injective _ (Fin.castSucc_injective 3) (by rw [hlin2', map_zero])
  -- step 4: degree `≤ 1` in `a₁`
  have hdeg0 : degreeOf (0 : Fin 4) (lgrad R j) ≤ 1 := by
    refine degreeOf_le_one_of_pderiv_pderiv _ ?_
    have hA : Aff (0 : Fin 8) (pderiv j R) := aff_pderiv j (aff_of_degreeOf_le (hR 0))
    rw [lgrad, pderiv_rename_sum, Fin.sum_univ_eight]
    simp only [levelMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_true]
    simp only [show ¬ ((1 : Fin 4) = 0) by decide, show ¬ ((2 : Fin 4) = 0) by decide,
      show ¬ ((3 : Fin 4) = 0) by decide, ite_false, add_zero]
    rw [pderiv_rename_sum, Fin.sum_univ_eight]
    simp only [levelMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_true]
    simp only [show ¬ ((1 : Fin 4) = 0) by decide, show ¬ ((2 : Fin 4) = 0) by decide,
      show ¬ ((3 : Fin 4) = 0) by decide, ite_false, add_zero]
    rw [pderiv_eq_zero_of_notMem_vars hA.eq.2, map_zero]
  have hlin0 : degreeOf (0 : Fin 4) E.lin = 0 := by
    have hc0 : ∀ p : R3, pderiv 0 p = 0 → degreeOf (0 : Fin 4) (rename Fin.castSucc p) = 0 :=
      fun p hp ↦ by
        rw [show (0 : Fin 4) = Fin.castSucc 0 from rfl,
          degreeOf_rename_of_injective (Fin.castSucc_injective 3)]
        exact degreeOf_eq_zero_of_pderiv_eq_zero hp
    refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
    · refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_X_of_ne (by decide), zero_add, hc0 _ hD0]
    · rw [hc0 _ hN0]
  have hren0 : ∀ p : R3, degreeOf (0 : Fin 4) (rename Fin.castSucc p) = degreeOf 0 p := fun p ↦
    degreeOf_rename_of_injective (Fin.castSucc_injective 3) 0
  have hlam0 : degreeOf 0 (E.lam j) ≤ 1 := by
    rw [hgrad, degreeOf_mul_eq hlin (fun h ↦ hlam (rename_injective _ (Fin.castSucc_injective 3)
      (by rw [h, map_zero]))), hlin0, zero_add, hren0] at hdeg0
    exact hdeg0
  have hM0deg : degreeOf 0 (mHat E.eN E.eD) ≤ 1 := by
    rw [hS, degreeOf_mul_eq hM0 hS0] at hlam0; omega
  have hpM : pderiv 2 (mHat E.eN E.eD) = rename cyc3 E.eD := by
    rw [mHat, map_add, Derivation.leibniz, pderiv_rename_cyc3_two hD0, pderiv_rename_cyc3_two hN0,
      pderiv_X_self]
    simp
  have hcyc : ∀ p : R3, degreeOf 0 (rename cyc3 p) = degreeOf 1 p := fun p ↦ by
    rw [show (0 : Fin 3) = cyc3 1 from rfl]
    exact degreeOf_rename_of_injective (by decide : Function.Injective cyc3) 1
  have hD1 : degreeOf 1 E.eD ≤ 1 := by
    rw [← hcyc, ← hpM]; exact (degreeOf_pderiv_le' 0 2 _).trans hM0deg
  have hN1 : degreeOf 1 E.eN ≤ 1 := by
    rw [← hcyc]
    have e : rename cyc3 E.eN = mHat E.eN E.eD - rename cyc3 E.eD * X 2 := by rw [mHat]; ring
    rw [e]
    refine (degreeOf_sub_le _ _ _).trans (max_le hM0deg ?_)
    rw [degreeOf_mul_X_of_ne _ (by decide), ← hpM]
    exact (degreeOf_pderiv_le' 0 2 _).trans hM0deg
  -- the normal form
  have eD' := eq_linear_X1 hD0 hD2 hD1
  have eN' := eq_linear_X1 hN0 hN2 hN1
  refine ⟨![E.eD.coeff 0, E.eD.coeff (Finsupp.single 1 1), E.eN.coeff 0,
    E.eN.coeff (Finsupp.single 1 1)], ?_, 1, one_ne_zero, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    apply hD
    rw [eD']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    rw [hc.1, hc.2]; simp
  · conv_lhs => rw [eD']
    simp
  · conv_lhs => rw [eN']
    simp

end

end IntegrableSystems.CubeType.O2ConjS1
