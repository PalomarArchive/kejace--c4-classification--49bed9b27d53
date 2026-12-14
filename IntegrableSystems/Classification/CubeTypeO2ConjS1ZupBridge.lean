module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Zup
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Pair2
public import IntegrableSystems.Classification.CubeTypeO2ConjSLead

/-!
# S1.8: the pair bridges at `Z_up = {1, …, 6}` (O2F-83h, O2F-83i)

Tickets `docs/formalization/o2-conjS-S18-tickets.md` §2 (83h, 83i). Jet tower
`docs/conjectures/o2-jet-tower.md` §§59, 65.

* `homogeneousComponent_zero_trAt`, `homogeneousComponent_one_trAt`: the components of order `0` and
  `1` of `R(X + x₀)` are `R(x₀)` and the differential `Σ_v ∂_vR(x₀)·X_v`.
* `eval_pderiv_loPt`: on `Λ̃` the gradient of a rule with exit data is `(y·eD + eN)·λ`, so it
  vanishes at the exit `y = ψ(a₁)` (`ExitData.IsPsi`).
* **`secondPairBridge`** (O2F-83i): `SecondPairBridge` over an infinite field, by
  `pairTower_of_frame` at `β = (a₀, a₁, a₂, ψ(a₁), ψ(a₂))` and `pairTower_leading` with `m = 2`,
  `n = 3`.
* **`pairTower_next7`** (for O2F-83h): if the leading upper table does not depend on bit 7 (upper
  leading form without `X₇`), its `upperAV2` vanishes, and the next `ε`-coefficient of a vanishing
  pair tower is the `PolarCons` expression.

Not claimed: `FirstPairBridge` (needs `pairTower_next7` applied to the jets, O2F-83h).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower O2Thm5Segre
open O2Thm12Pair

noncomputable section

variable {K : Type*} [Field K]

/-! ## Components of order `0` and `1` of a translate -/

private theorem hc_mul_homogeneous {σ : Type*} {d : ℕ} {h : MvPolynomial σ K}
    (hh : h.IsHomogeneous d) (n : ℕ) (p : MvPolynomial σ K) :
    homogeneousComponent n (h * p) = if d ≤ n then h * homogeneousComponent (n - d) p else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    have hm : (h * monomial e c).IsHomogeneous (d + e.degree) :=
      hh.mul (isHomogeneous_monomial c rfl)
    rw [homogeneousComponent_of_mem hm,
      homogeneousComponent_of_mem (isHomogeneous_monomial c (rfl : e.degree = e.degree))]
    by_cases h1 : n = d + e.degree
    · have h2 : d ≤ n := by omega
      have h3 : n - d = e.degree := by omega
      simp [h1]
    · by_cases h2 : d ≤ n
      · have : n - d ≠ e.degree := by omega
        simp [h1, h2, this]
      · simp [h1, h2]
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, map_add, mul_add]
    split_ifs <;> simp

private theorem trAt_eq_aeval' {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (x₀ : Fin 8 → K) :
    trAt x₀ R = aeval (fun v ↦ X v + C (x₀ v)) R := by
  conv_rhs => rw [← Multiaffine.polynomial_recover R hR]
  simp [trAt, cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

theorem shift8_components (a : Fin 8 → K) (f : MvPolynomial (Fin 8) K) :
    homogeneousComponent 0 (aeval (fun k ↦ X k + C (a k)) f) = C (eval a f) ∧
      homogeneousComponent 1 (aeval (fun k ↦ X k + C (a k)) f) =
        ∑ k, C (eval a (pderiv k f)) * X k := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨?_, ?_⟩
    · simp
    · have h : (aeval (fun k ↦ X k + C (a k)) (C c : MvPolynomial (Fin 8) K)).IsHomogeneous 0 := by
        simpa using isHomogeneous_C _ c
      rw [homogeneousComponent_of_mem h]; simp
  | add p q hp hq =>
    refine ⟨?_, ?_⟩
    · rw [map_add, map_add, hp.1, hq.1, map_add, ← C_add]
    · rw [map_add, map_add, hp.2, hq.2]
      simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have e : aeval (fun k ↦ X k + C (a k)) (p * X n) =
        X n * aeval (fun k ↦ X k + C (a k)) p + C (a n) * aeval (fun k ↦ X k + C (a k)) p := by
      simp only [map_mul, aeval_X]; ring
    have hX : (X n : MvPolynomial (Fin 8) K).IsHomogeneous 1 := isHomogeneous_X K n
    refine ⟨?_, ?_⟩
    · rw [e, map_add, hc_mul_homogeneous hX, homogeneousComponent_C_mul,
        hp.1]
      simp [mul_comm]
    · rw [e, map_add, hc_mul_homogeneous hX, homogeneousComponent_C_mul,
        hp.2]
      simp only [le_refl, ite_true, Nat.sub_self, hp.1]
      have hd : ∀ k, eval a (pderiv k (p * X n)) =
          eval a (pderiv k p) * a n + (if n = k then eval a p else 0) := fun k ↦ by
        rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          eval_X]
        by_cases h : n = k
        · subst h; simp; ring
        · simp [h]; ring
      simp only [hd, add_mul, Finset.sum_add_distrib, C_add, C_mul]
      have h2 : ∑ x, C (if n = x then MvPolynomial.eval a p else 0) * X x =
          X n * C (MvPolynomial.eval a p) := by
        rw [Finset.sum_eq_single n]
        · simp [mul_comm]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      rw [h2, Finset.mul_sum, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem homogeneousComponent_zero_trAt {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (x₀ : Fin 8 → K) : homogeneousComponent 0 (trAt x₀ R) = C (eval x₀ R) := by
  rw [trAt_eq_aeval' hR]; exact (shift8_components x₀ R).1

theorem homogeneousComponent_one_trAt {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (x₀ : Fin 8 → K) :
    homogeneousComponent 1 (trAt x₀ R) = ∑ k, C (eval x₀ (pderiv k R)) * X k := by
  rw [trAt_eq_aeval' hR]; exact (shift8_components x₀ R).2

/-! ## The gradient on `Λ̃` vanishes at the exit -/

omit [Field K] in
theorem loPt_eq_comp {K : Type*} (a₀ a₁ a₂ y : K) : loPt a₀ a₁ a₂ y = ![a₀, a₁, a₂, y] ∘ levelMap := by
  funext v; fin_cases v <;> rfl

theorem eval_loPt_of_typeAlpha {R : MvPolynomial (Fin 8) K} (h : TypeAlpha R) (a₀ a₁ a₂ y : K) :
    eval (loPt a₀ a₁ a₂ y) R = 0 := by
  rw [loPt_eq_comp, ← eval_rename, h, map_zero]

theorem eval_pderiv_loPt {R : MvPolynomial (Fin 8) K} (E : ExitData R) (a : Fin 3 → K) (y : K)
    (v : Fin 8) :
    eval (loPt (a 0) (a 1) (a 2) y) (pderiv v R) =
      (y * eval a E.eD + eval a E.eN) * eval a (E.lam v) := by
  have h := congrArg (eval ![a 0, a 1, a 2, y]) (E.grad v)
  rw [lgrad, eval_rename, ← loPt_eq_comp] at h
  rw [h]
  have hc : (![a 0, a 1, a 2, y] : Fin 4 → K) ∘ Fin.castSucc = a := by
    funext i; fin_cases i <;> rfl
  simp [eval_rename, hc]

/-- At the exit `y = ψ(a₁)` the gradient of `R` on `Λ̃` vanishes. -/
theorem eval_pderiv_loPt_psi {R : MvPolynomial (Fin 8) K} (E : ExitData R) {m : Fin 4 → K}
    (hm : E.IsPsi m) (a : Fin 3 → K) (ha : m 0 + m 1 * a 1 ≠ 0) (v : Fin 8) :
    eval (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) (pderiv v R) = 0 := by
  obtain ⟨-, c, -, hD, hN⟩ := hm
  rw [eval_pderiv_loPt, hD, hN]
  simp only [map_mul, map_add, eval_C, eval_X, psiV]
  have : -(m 2 + m 3 * a 1) / (m 0 + m 1 * a 1) * (c * (m 0 + m 1 * a 1)) +
      c * (m 2 + m 3 * a 1) = 0 := by
    rw [mul_comm c, ← mul_assoc, div_mul_cancel₀ _ ha]; ring
  rw [this, zero_mul]

/-- The components of order `0` and `1` of the translate at a level point with the exit as top
vanish. -/
theorem homogeneousComponent_lt_two_jet {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (E : ExitData R) {m : Fin 4 → K} (hm : E.IsPsi m) (a : Fin 3 → K)
    (ha : m 0 + m 1 * a 1 ≠ 0) :
    ∀ k < 2, homogeneousComponent k (trAt (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) R) = 0 := by
  intro k hk
  interval_cases k
  · rw [homogeneousComponent_zero_trAt hR, eval_loPt_of_typeAlpha hα, C_0]
  · rw [homogeneousComponent_one_trAt hR]
    exact Finset.sum_eq_zero fun v _ ↦ by rw [eval_pderiv_loPt_psi E hm a ha, C_0, zero_mul]

/-! ## O2F-83i: the second pair -/

theorem upPt3_apply (m : Fin 4 → K) (a : Fin 3 → K) :
    loPt (upPt3 m a 0) (upPt3 m a 1) (upPt3 m a 2) = loPt (a 1) (a 2) (psiV m (a 1)) := rfl

/-- **O2F-83i. The second pair bridge** (over an infinite field). -/
theorem secondPairBridge [Infinite K] : SecondPairBridge (K := K) := by
  intro R E m hS hKp
  obtain ⟨g₀, hg₀, hg₀a⟩ := hKp
  have hm0 : ∀ i : Fin 3, (C (m 0) + C (m 1) * X i : MvPolynomial (Fin 3) K) ≠ 0 := by
    intro i h
    rcases hS.psi.1 with h0 | h1
    · have := congrArg (eval (fun _ ↦ (0 : K))) h
      simp at this; exact h0 this
    · have := congrArg (eval (fun _ ↦ (1 - m 0) / m 1)) h
      simp only [map_add, map_mul, eval_C, eval_X, map_zero] at this
      rw [mul_div_cancel₀ _ h1] at this
      simp at this
  have hm01 := hm0 1
  have hm02 := hm0 2
  refine ⟨g₀ * (C (m 0) + C (m 1) * X 1) * (C (m 0) + C (m 1) * X 2),
    mul_ne_zero (mul_ne_zero hg₀ hm01) hm02, fun a ha ↦ ?_⟩
  simp only [map_mul, map_add, eval_C, eval_X, mul_ne_zero_iff] at ha
  obtain ⟨⟨hga, ha1⟩, ha2⟩ := ha
  have hα : TypeAlpha R := hS.ord.1
  intro j
  have hT : PairTower (trAt (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) R)
      (trAt (loPt (a 1) (a 2) (psiV m (a 1)) (psiV m (a 2))) R) := by
    have e0 : eval (fun v ↦ (![a 0, a 1, a 2, psiV m (a 1), psiV m (a 2)] : Fin 5 → K) (lvLo v)) R
        = 0 := by
      rw [← loPt_eq]; exact eval_loPt_of_typeAlpha hα _ _ _ _
    have e1 : eval (fun v ↦ (![a 0, a 1, a 2, psiV m (a 1), psiV m (a 2)] : Fin 5 → K) (lvUp v)) R
        = 0 := by
      rw [← loPt_eq_up]; exact eval_loPt_of_typeAlpha hα _ _ _ _
    have h := pairTower_of_frame hS.ma hS.ga _ e0 e1
    rwa [← loPt_eq, ← loPt_eq_up] at h
  have hlo := homogeneousComponent_lt_two_jet hS.ma hα E hS.psi a ha1
  have hup : ∀ k < 3, homogeneousComponent k
      (trAt (loPt (a 1) (a 2) (psiV m (a 1)) (psiV m (a 2))) R) = 0 := by
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact homogeneousComponent_lt_two_jet hS.ma hα E hS.psi (upPt3 m a) ha2 k hk
    · exact hg₀a a hga
  exact O2ConjSInfra.pairTower_leading (polyMA_trAt _ _) (polyMA_trAt _ _) (by norm_num)
    (by norm_num) hlo hup hT j

/-! ## `pairTower_next7`: the next coefficient when the leading upper form has no `X₇` -/

section Ring

variable {A : Type*} [CommRing A]

/-- `homogV` with `n 7 = 1`, `d 7 = 0` vanishes on a table that does not depend on bit 7. -/
theorem homogV_eq_zero_of_bit7 {V : Finset (Fin 8) → A} {n d : Fin 8 → MvPolynomial (Fin 11) A}
    (hn : n 7 = 1) (hd : d 7 = 0) (hV : ∀ S, 7 ∉ S → V (insert 7 S) = V S) : homogV V n d = 0 := by
  unfold homogV
  rw [← Finset.powerset_univ,
    show (Finset.univ : Finset (Fin 8)) = insert 7 (Finset.univ.erase 7) by simp,
    Finset.sum_powerset_insert (Finset.notMem_erase 7 _), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have h7 : (7 : Fin 8) ∉ t := fun h ↦ by
    have := Finset.mem_powerset.mp ht h; simp at this
  have h7c : (7 : Fin 8) ∈ tᶜ := Finset.mem_compl.mpr h7
  rw [hV t h7, Finset.prod_insert h7, Finset.compl_insert, ← Finset.mul_prod_erase _ _ h7c, hn, hd]
  ring

theorem upperAV2_eq_zero_of_bit7 (Vlo : Finset (Fin 8) → A) {U : Finset (Fin 8) → A}
    (hU : ∀ S, 7 ∉ S → U (insert 7 S) = U S) (i : Fin 4) : upperAV2 Vlo U i = 0 :=
  homogV_eq_zero_of_bit7 (by fin_cases i <;> rfl) (by fin_cases i <;> rfl) hU

end Ring

/-- **The next `ε`-coefficient when the leading upper table does not depend on bit 7** (upper
leading form without `X₇`, O2F-83h). Tables `ε^p·L`, `ε^q·U` over `K[ε]` with vanishing cross
polynomial `(i, j)`; if `U(0)` does not depend on bit 7, then
`B(L(0); U(0))_i·A(L(0); U(1))_j = B(L(0); U(0))_j·A(L(0); U(1))_i`. -/
theorem pairTower_next7 {L U : Finset (Fin 8) → Polynomial K} {p q : ℕ} {i j : Fin 4}
    (h : crossPolyV2 (fun S ↦ Polynomial.X ^ p * L S) (fun S ↦ Polynomial.X ^ q * U S) i j = 0)
    (hU : ∀ S, 7 ∉ S → (U (insert 7 S)).coeff 0 = (U S).coeff 0) :
    upperBV2 (fun S ↦ (L S).coeff 0) (fun S ↦ (U S).coeff 0) i *
        upperAV2 (fun S ↦ (L S).coeff 0) (fun S ↦ (U S).coeff 1) j -
      upperBV2 (fun S ↦ (L S).coeff 0) (fun S ↦ (U S).coeff 0) j *
        upperAV2 (fun S ↦ (L S).coeff 0) (fun S ↦ (U S).coeff 1) i = 0 := by
  rw [crossPolyV2_smul] at h
  have hX : (C (((Polynomial.X : Polynomial K) ^ p) ^ 6 * (Polynomial.X ^ q) ^ 2) :
      MvPolynomial (Fin 11) (Polynomial K)) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero))
      (pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero))
  have h1 : crossPolyV2 L U i j = 0 := (mul_eq_zero.mp h).resolve_left hX
  set U₀ : Finset (Fin 8) → Polynomial K := fun S ↦ Polynomial.C ((U S).coeff 0)
  set U' : Finset (Fin 8) → Polynomial K := fun S ↦ (U S).divX
  have hdec : U = fun S ↦ U₀ S + Polynomial.X * U' S := by
    funext S; simp only [U₀, U']; rw [add_comm, Polynomial.X_mul_divX_add]
  have hU₀ : ∀ S, 7 ∉ S → U₀ (insert 7 S) = U₀ S := fun S hS ↦ by simp [U₀, hU S hS]
  have hA : ∀ k, upperAV2 L U₀ k = 0 := upperAV2_eq_zero_of_bit7 L hU₀
  have hcp : crossPolyV2 L U₀ i j = 0 := by simp [crossPolyV2, hA]
  have hpol : crossPolV2 L U₀ U' i j =
      upperBV2 L U₀ i * upperAV2 L U' j - upperBV2 L U₀ j * upperAV2 L U' i := by
    simp [crossPolV2, hA]
  rw [hdec, crossPolyV2_add_smul, hcp, zero_add, pow_two, mul_assoc, ← mul_add, hpol] at h1
  have hX1 : (C (Polynomial.X : Polynomial K) : MvPolynomial (Fin 11) (Polynomial K)) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact Polynomial.X_ne_zero
  have h2 := congrArg (map (Polynomial.constantCoeff (R := K)))
    ((mul_eq_zero.mp h1).resolve_left hX1)
  rw [map_add, map_mul, map_C, Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero, C_0,
    zero_mul, add_zero, map_sub, map_mul, map_mul, map_upperBV2, map_upperBV2, map_upperAV2,
    map_upperAV2, map_zero] at h2
  have eL : (Polynomial.constantCoeff (R := K)) ∘ L = fun S ↦ (L S).coeff 0 := by
    funext S; simp [Polynomial.constantCoeff_apply]
  have eU₀ : (Polynomial.constantCoeff (R := K)) ∘ U₀ = fun S ↦ (U S).coeff 0 := by
    funext S; simp [U₀, Polynomial.constantCoeff_apply]
  have eU' : (Polynomial.constantCoeff (R := K)) ∘ U' = fun S ↦ (U S).coeff 1 := by
    funext S; simp [U', Polynomial.constantCoeff_apply, Polynomial.coeff_divX]
  rw [eL, eU₀, eU'] at h2
  exact h2

end

end IntegrableSystems.CubeType.O2ConjS1
