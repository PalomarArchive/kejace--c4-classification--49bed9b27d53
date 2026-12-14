module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18RMob
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18WForm
public import IntegrableSystems.Classification.CubeTypeO2ConjS1TopsCfg
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm631Tower
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFLow

/-!
# S1.8, Möbius exit, `g′ ≢ 0`: Proposition 65.9 (`Prop65_9`, O2F-86k)

Jet tower `docs/conjectures/o2-jet-tower.md` §65, Proposition 65.9.

Proves `prop65_9 [CharZero K] : Prop65_9 (K := K)`:
1. `singleSupp_of_notGZero`: for `¬ E.GZero` and `IsTypeL R E m` (`mobDet m ≠ 0`), evaluating
   `bRule l ![0, p, 0] κ = lamF l * (X 7 - C p * X 3 - linD c)` at `e₁, e₂, e₃` forces
   `SingleSupp R E m v` for the unique `v ∈ {1, 2, 3}` with `E.lam v = 0`, while the other two
   level-one gradients `E.lam p, E.lam q` are nonzero.
2. `wFormV` gives the W-form `(m₀ + m₁ X_v) R = ∂₇R · N_v + (X_p − X_v)(X_q − X_v) w`.
3. For each `v ∈ {1, 2, 3}`, a single explicit 8-parameter coincidence family `z ∘ κ_v` makes two
   lower faces solve to `ψ(z_r)` and the other two coincide (`y*`); clearing the multiaffine
   denominators of `∂₇R` on two upper faces with coincidences at slot `v` gives polynomials whose
   nonvanishing is witnessed at the two specializations where `y* = ψ(z_r)` (using `t631_grad`
   and `E.lam p, E.lam q ≠ 0`). A generic point contradicts GA via `false_of_two_upper`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Finset MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open Function (update update_self update_of_ne)

noncomputable section

variable {K : Type*} [Field K]

section Helpers

private theorem exists_eval_ne_zero [Infinite K] {σ : Type*} [Fintype σ] {p : MvPolynomial σ K}
    (hp : p ≠ 0) : ∃ x : σ → K, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x ↦ by simpa using h x)

private theorem dpsi_ne_zero {m : Fin 4 → K} (hm : mobDet m ≠ 0) {u : K}
    (hu : m 0 + m 1 * u ≠ 0) : dpsi m u ≠ 0 := by
  rw [dpsi]
  refine div_ne_zero (fun h ↦ hm ?_) (pow_ne_zero 2 hu)
  rw [mobDet]; linear_combination -h

private theorem typeL_c_eqs {l : Fin 4 → K} {p : K} {κ : Fin 2 → Fin 2 → K} {c : Fin 2 → K}
    (h : bRule l ![0, p, 0] κ = lamF l * (X 7 - C p * X 3 - linD c)) :
    l 0 * c 0 = 0 ∧ l 1 * c 1 = 0 ∧ (-l 0 - l 1) * (p - c 0 - c 1) = 0 := by
  have e1 := congrArg (eval ![0, 1, 0, 0, 0, 0, 0, 0]) h
  have e2 := congrArg (eval ![0, 0, 1, 0, 0, 0, 0, 0]) h
  have e3 := congrArg (eval ![0, 0, 0, 1, 0, 0, 0, 0]) h
  simp [bRule, lamF, linD] at e1 e2 e3
  exact ⟨mul_eq_zero.mpr e1, mul_eq_zero.mpr e2, by linear_combination e3⟩

/-- **Step 1 of Prop 65.9**: `¬ E.GZero` and `IsTypeL` force `SingleSupp R E m v` for the unique
`v ∈ {1, 2, 3}` with `E.lam v = 0`, and the other two level-one gradients are nonzero. -/
private theorem singleSupp_of_notGZero [CharZero K] {R : MvPolynomial (Fin 8) K} {E : ExitData R}
    {m : Fin 4 → K} (hS : S18Setting R E m) (hm : mobDet m ≠ 0) (hG : ¬ E.GZero)
    (hL : IsTypeL R E m) :
    (SingleSupp R E m 1 ∧ E.lam 2 ≠ 0 ∧ E.lam 3 ≠ 0) ∨
    (SingleSupp R E m 2 ∧ E.lam 1 ≠ 0 ∧ E.lam 3 ≠ 0) ∨
    (SingleSupp R E m 3 ∧ E.lam 1 ≠ 0 ∧ E.lam 2 ≠ 0) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨a₀, ha₀⟩ := exists_eval_ne_zero hS.eD
  have hl3 : E.lam 3 = -E.lam 1 - E.lam 2 := lam_three E hS.ord.1 a₀ ha₀
  obtain ⟨gT, hgT, hgenT⟩ := typeL_shape_generic lowNF hS hL
  obtain ⟨hm01, -⟩ := hS.psi
  set lin1 : MvPolynomial (Fin 3) K := C (m 0) + C (m 1) * X 1
  have hlin1 : lin1 ≠ 0 := linPsi_ne_zero86 hm01 1
  have hAt : ∀ (a : Fin 3 → K) (c : Fin 2 → K),
      eval a lin1 ≠ 0 →
      jet R a (psiV m (a 1)) 2 = lamF (E.lamAt a) * (X 7 - C (dpsi m (a 1)) * X 3 - linD c) →
      E.lamAt a 0 * c 0 = 0 ∧ E.lamAt a 1 * c 1 = 0 ∧
        (-E.lamAt a 0 - E.lamAt a 1) * (dpsi m (a 1) - c 0 - c 1) = 0 := by
    intro a c hlin hj
    have hlin' : m 0 + m 1 * a 1 ≠ 0 := by simpa [lin1] using hlin
    obtain ⟨κ, hκ⟩ := lowNF R E m hS a hlin'
    exact typeL_c_eqs (hκ.symm.trans hj)
  by_cases h1 : E.lam 1 = 0
  · have h2 : E.lam 2 ≠ 0 := fun h2 ↦ hG ⟨h1, h2⟩
    have h3 : E.lam 3 ≠ 0 := by rw [hl3, h1]; simpa using h2
    left
    refine ⟨⟨gT * lin1 * E.eD * E.lam 2,
      mul_ne_zero (mul_ne_zero (mul_ne_zero hgT hlin1) hS.eD) h2, fun a ha ↦ ?_⟩, h2, h3⟩
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
    obtain ⟨⟨⟨hga, hlin⟩, hDa⟩, hl2a⟩ := ha
    obtain ⟨c, hc⟩ := hgenT a hga
    obtain ⟨-, hc1, hc3⟩ := hAt a c hlin hc
    have h1a : E.lamAt a 0 = 0 := by simp [ExitData.lamAt, h1]
    have h2a : E.lamAt a 1 ≠ 0 := mul_ne_zero hDa hl2a
    have e1 : c 1 = 0 := (mul_eq_zero.mp hc1).resolve_left h2a
    have e0 : c 0 = dpsi m (a 1) := by
      have h3a : -E.lamAt a 0 - E.lamAt a 1 ≠ 0 := by rw [h1a, neg_zero, zero_sub]; exact neg_ne_zero.mpr h2a
      have := (mul_eq_zero.mp hc3).resolve_left h3a
      linear_combination -this - e1
    have hceq : c = ![dpsi m (a 1), 0] := by funext i; fin_cases i <;> simp [e0, e1]
    rw [hc, hceq, ← (singleSupp_shape (dpsi m (a 1)) (E.lamAt a)).1]
  · by_cases h2 : E.lam 2 = 0
    · have h3 : E.lam 3 ≠ 0 := by rw [hl3, h2]; simpa using h1
      right; left
      refine ⟨⟨gT * lin1 * E.eD * E.lam 1,
        mul_ne_zero (mul_ne_zero (mul_ne_zero hgT hlin1) hS.eD) h1, fun a ha ↦ ?_⟩, h1, h3⟩
      simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
      obtain ⟨⟨⟨hga, hlin⟩, hDa⟩, hl1a⟩ := ha
      obtain ⟨c, hc⟩ := hgenT a hga
      obtain ⟨hc0, -, hc3⟩ := hAt a c hlin hc
      have h2a : E.lamAt a 1 = 0 := by simp [ExitData.lamAt, h2]
      have h1a : E.lamAt a 0 ≠ 0 := mul_ne_zero hDa hl1a
      have e0 : c 0 = 0 := (mul_eq_zero.mp hc0).resolve_left h1a
      have e1 : c 1 = dpsi m (a 1) := by
        have h3a : -E.lamAt a 0 - E.lamAt a 1 ≠ 0 := by rw [h2a, sub_zero]; exact neg_ne_zero.mpr h1a
        have := (mul_eq_zero.mp hc3).resolve_left h3a
        linear_combination -this - e0
      have hceq : c = ![0, dpsi m (a 1)] := by funext i; fin_cases i <;> simp [e0, e1]
      rw [hc, hceq, ← (singleSupp_shape (dpsi m (a 1)) (E.lamAt a)).2.1]
    · by_cases h3 : E.lam 3 = 0
      · right; right
        refine ⟨⟨gT * lin1 * E.eD * E.lam 1 * E.lam 2,
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hgT hlin1) hS.eD) h1) h2,
          fun a ha ↦ ?_⟩, h1, h2⟩
        simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
        obtain ⟨⟨⟨⟨hga, hlin⟩, hDa⟩, hl1a⟩, hl2a⟩ := ha
        obtain ⟨c, hc⟩ := hgenT a hga
        obtain ⟨hc0, hc1, -⟩ := hAt a c hlin hc
        have e0 : c 0 = 0 := (mul_eq_zero.mp hc0).resolve_left (mul_ne_zero hDa hl1a)
        have e1 : c 1 = 0 := (mul_eq_zero.mp hc1).resolve_left (mul_ne_zero hDa hl2a)
        have hceq : c = ![0, 0] := by funext i; fin_cases i <;> simp [e0, e1]
        rw [hc, hceq, ← (singleSupp_shape (dpsi m (a 1)) (E.lamAt a)).2.2]
      · exfalso
        obtain ⟨a, ha⟩ := exists_eval_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hgT hlin1) hS.eD) h1) h2) h3)
        simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
        obtain ⟨⟨⟨⟨⟨hga, hlin⟩, hDa⟩, hl1a⟩, hl2a⟩, hl3a⟩ := ha
        obtain ⟨c, hc⟩ := hgenT a hga
        obtain ⟨hc0, hc1, hc3⟩ := hAt a c hlin hc
        have e0 : c 0 = 0 := (mul_eq_zero.mp hc0).resolve_left (mul_ne_zero hDa hl1a)
        have e1 : c 1 = 0 := (mul_eq_zero.mp hc1).resolve_left (mul_ne_zero hDa hl2a)
        have h3a : -E.lamAt a 0 - E.lamAt a 1 ≠ 0 := by
          have : -E.lamAt a 0 - E.lamAt a 1 = eval a E.eD * eval a (E.lam 3) := by
            simp only [ExitData.lamAt, hl3, map_sub, map_neg, Matrix.cons_val]; ring
          rw [this]; exact mul_ne_zero hDa hl3a
        have hp0 : dpsi m (a 1) = 0 := by
          have := (mul_eq_zero.mp hc3).resolve_left h3a
          linear_combination this + e0 + e1
        exact dpsi_ne_zero hm (by simpa [lin1] using hlin) hp0

/-- Shifting one level-one slot `k ∈ {1, 2, 3}` of `loPt a₀ a₁ a₂ 0` evaluates `∂₇R` to
`(t − a₁) · eD(a) · λ_k(a)`. -/
private theorem eval_pderiv7_shift [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (E : ExitData R) (hl7 : E.lam 7 = 0) (a : Fin 3 → K) {k : Fin 8} (hk : k = 1 ∨ k = 2 ∨ k = 3)
    (t : K) :
    eval (update (loPt (a 0) (a 1) (a 2) 0) k t) (pderiv 7 R) =
      (t - a 1) * (eval a E.eD * eval a (E.lam k)) := by
  have haff : Aff k (pderiv 7 R) := aff_pderiv 7 (aff_of_degreeOf_le (hR k))
  obtain ⟨he, hkv⟩ := haff.eq
  have hloG := t631_grad hR E hl7 a
  have h0 : eval (loPt (a 0) (a 1) (a 2) 0) (pderiv 7 R) = 0 := hloG.1 0
  have h1 : eval (loPt (a 0) (a 1) (a 2) 0) (pderiv k (pderiv 7 R)) = eval a E.eD * eval a (E.lam k) :=
    hloG.2 k
  have hlk : loPt (a 0) (a 1) (a 2) 0 k = a 1 := by rcases hk with rfl | rfl | rfl <;> rfl
  have eA := congrArg (eval (update (loPt (a 0) (a 1) (a 2) 0) k t)) he
  have eB := congrArg (eval (loPt (a 0) (a 1) (a 2) 0)) he
  simp only [map_add, map_mul, eval_X, update_self, hlk] at eA eB
  have hpu : eval (update (loPt (a 0) (a 1) (a 2) 0) k t) (pderiv k (pderiv 7 R)) =
      eval (loPt (a 0) (a 1) (a 2) 0) (pderiv k (pderiv 7 R)) :=
    eval_congr_vars8 fun i hi ↦ update_of_ne (fun h ↦ by rw [h] at hi; exact hkv hi) _ _
  have hzu : eval (update (loPt (a 0) (a 1) (a 2) 0) k t) (zs k (pderiv 7 R)) =
      eval (loPt (a 0) (a 1) (a 2) 0) (zs k (pderiv 7 R)) :=
    eval_congr_vars8 fun i hi ↦ update_of_ne (fun h ↦ by rw [h] at hi; exact notMem_vars_zs_self k (pderiv 7 R) hi) _ _
  rw [hpu, hzu, h1] at eA
  rw [h0, h1] at eB
  linear_combination eA - eB

/-- Clear denominators of a multiaffine polynomial `P : MvPolynomial (Fin 8) K` evaluated at
`k ↦ L k / U k`. -/
private def clearU (P : MvPolynomial (Fin 8) K) (L U : Fin 8 → MvPolynomial (Fin 11) K) :
    MvPolynomial (Fin 11) K :=
  ∑ s ∈ P.support, C (P.coeff s) * ∏ k : Fin 8, if s k = 0 then U k else L k

private theorem eval_clearU {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (L U : Fin 8 → MvPolynomial (Fin 11) K) (z : Fin 11 → K) (hU : ∀ k, eval z (U k) ≠ 0) :
    eval z (clearU P L U) =
      (∏ k : Fin 8, eval z (U k)) * eval (fun k ↦ eval z (L k) / eval z (U k)) P := by
  classical
  rw [clearU, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [map_mul, eval_C, map_prod]
  have hprod : (∏ k : Fin 8, eval z (if s k = 0 then U k else L k)) =
      (∏ k : Fin 8, eval z (U k)) * ∏ k : Fin 8, (eval z (L k) / eval z (U k)) ^ s k := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hle : s k ≤ 1 := (degreeOf_le_iff.mp (hP k)) s hs
    by_cases h0 : s k = 0
    · simp [h0]
    · have h1 : s k = 1 := by omega
      simp [h1, mul_div_cancel₀ _ (hU k)]
  rw [hprod]; ring

private theorem polyMA_pderiv7 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    PolyMA (pderiv 7 R) := fun v ↦ (aff_pderiv 7 (aff_of_degreeOf_le (hR v))).degreeOf_le

/-- Clear denominators of `Q(z_a, z_b, ψ(z_r))` in `MvPolynomial (Fin 11) K`. -/
private def clear3 (Q : MvPolynomial (Fin 3) K) (a b r : Fin 11) (m : Fin 4 → K) :
    MvPolynomial (Fin 11) K :=
  let d := Q.degreeOf 2
  ∑ s ∈ Q.support, C (Q.coeff s) * X a ^ (s 0) * X b ^ (s 1) *
    (-(C (m 2) + C (m 3) * X r)) ^ (s 2) * (C (m 0) + C (m 1) * X r) ^ (d - s 2)

private theorem eval_clear3 (Q : MvPolynomial (Fin 3) K) (a b r : Fin 11) (m : Fin 4 → K)
    (z : Fin 11 → K) (hr : m 0 + m 1 * z r ≠ 0) :
    eval z (clear3 Q a b r m) =
      (m 0 + m 1 * z r) ^ (Q.degreeOf 2) * eval ![z a, z b, psiV m (z r)] Q := by
  classical
  rw [clear3, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hle : s 2 ≤ Q.degreeOf 2 := (degreeOf_le_iff.mp le_rfl) s hs
  simp only [map_mul, map_pow, map_neg, map_add, eval_C, eval_X, Fin.prod_univ_three,
    Matrix.cons_val, psiV]
  have hpow : (m 0 + m 1 * z r) ^ Q.degreeOf 2 * (-(m 2 + m 3 * z r) / (m 0 + m 1 * z r)) ^ s 2 =
      (-(m 2 + m 3 * z r)) ^ s 2 * (m 0 + m 1 * z r) ^ (Q.degreeOf 2 - s 2) := by
    rw [div_pow]
    conv_lhs => rw [show Q.degreeOf 2 = (Q.degreeOf 2 - s 2) + s 2 by omega, pow_add]
    field_simp [hr]
  linear_combination (Q.coeff s * z a ^ s 0 * z b ^ s 1) * (-hpow)

private theorem exists_eval_psi_ne_zero [Infinite K] {Q : MvPolynomial (Fin 3) K} (hQ : Q ≠ 0)
    {m : Fin 4 → K} (hm : mobDet m ≠ 0) :
    ∃ a₀ a₁ r : K, m 0 + m 1 * r ≠ 0 ∧ eval ![a₀, a₁, psiV m r] Q ≠ 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_eval_ne_zero hQ
  set q : Polynomial K := aeval ![Polynomial.C (b 0), Polynomial.C (b 1), Polynomial.X] Q
  have hq_eval : ∀ t : K, q.eval t = eval ![b 0, b 1, t] Q := fun t ↦ by
    have hcomp := congrArg (fun φ : MvPolynomial (Fin 3) K →ₐ[K] K ↦ φ Q)
      (comp_aeval (![Polynomial.C (b 0), Polynomial.C (b 1), Polynomial.X] : Fin 3 → Polynomial K)
        (Polynomial.aeval t))
    simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at hcomp
    have hf : (fun i : Fin 3 ↦ Polynomial.eval t ((![Polynomial.C (b 0), Polynomial.C (b 1), Polynomial.X] : Fin 3 → Polynomial K) i)) = ![b 0, b 1, t] := by
      funext i; fin_cases i <;> simp
    rw [hcomp, hf]
    exact congrArg (fun φ : MvPolynomial (Fin 3) K →+* K ↦ φ Q)
      (MvPolynomial.coe_aeval_eq_eval ![b 0, b 1, t])
  have hq_ne : q ≠ 0 := fun h0 ↦ hb (by
    have e := hq_eval (b 2)
    rw [h0, Polynomial.eval_zero] at e
    have eb : ![b 0, b 1, b 2] = b := by funext i; fin_cases i <;> rfl
    rw [eb] at e; exact e.symm)
  set S : Finset K := q.roots.toFinset
  have hfin_bad : ({r : K | m 0 + m 1 * r = 0} ∪ {r : K | m 0 + m 1 * r ≠ 0 ∧ psiV m r ∈ S}).Finite := by
    refine Set.Finite.union ?_ ?_
    · refine Set.Subsingleton.finite fun r₁ hr₁ r₂ hr₂ ↦ ?_
      simp only [Set.mem_ofPred_eq] at hr₁ hr₂
      by_cases hm1 : m 1 = 0
      · exfalso; rw [hm1, zero_mul, add_zero] at hr₁
        exact hm (by simp [mobDet, hr₁, hm1])
      · have : m 1 * (r₁ - r₂) = 0 := by linear_combination hr₁ - hr₂
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hm1)
    · refine Set.Finite.of_finite_image (f := psiV m) (S.finite_toSet.subset fun y hy ↦ by
        obtain ⟨r, ⟨-, hrS⟩, rfl⟩ := hy; exact hrS) ?_
      intro r₁ hr₁ r₂ hr₂ heq
      exact psiV_injective hm hr₁.1 hr₂.1 heq
  obtain ⟨r, -, hr⟩ := (Set.infinite_univ.sdiff hfin_bad).nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hr
  have hr_den : m 0 + m 1 * r ≠ 0 := hr.1
  have hr_nmem : psiV m r ∉ S := fun hS ↦ hr.2 ⟨hr_den, hS⟩
  refine ⟨b 0, b 1, r, hr_den, ?_⟩
  rw [← hq_eval]
  intro h0
  exact hr_nmem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))

private theorem clear3_ne_zero [Infinite K] {Q : MvPolynomial (Fin 3) K} (hQ : Q ≠ 0)
    {a b r : Fin 11} (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r)
    {m : Fin 4 → K} (hm : mobDet m ≠ 0) : clear3 Q a b r m ≠ 0 := by
  classical
  obtain ⟨a₀, a₁, rv, hden, hev⟩ := exists_eval_psi_ne_zero hQ hm
  set z : Fin 11 → K := update (update (update (0 : Fin 11 → K) r rv) b a₁) a a₀
  have hza : z a = a₀ := by simp [z]
  have hzb : z b = a₁ := by simp [z, hab.symm]
  have hzr : z r = rv := by simp [z, har.symm, hbr.symm]
  intro h0
  have e := congrArg (eval z) h0
  rw [eval_clear3 Q a b r m z (by rwa [hzr]), hza, hzb, hzr, map_zero] at e
  exact mul_ne_zero (pow_ne_zero _ hden) hev e

private theorem gam11_ne_zero' {m : Fin 4 → K} (hm : mobDet m ≠ 0) (r : Fin 11) :
    (C (m 0) + C (m 1) * X r : MvPolynomial (Fin 11) K) ≠ 0 := by
  intro h0
  have e0 := congrArg (eval (0 : Fin 11 → K)) h0
  have e1 := congrArg (eval (Pi.single r 1)) h0
  simp at e0 e1
  rw [e0, zero_add] at e1
  exact hm (by simp [mobDet, e0, e1])

private theorem X11_sub_ne_zero' {i j : Fin 11} (h : i ≠ j) :
    (X i - X j : MvPolynomial (Fin 11) K) ≠ 0 := by
  intro h0
  have e := congrArg (eval (Pi.single i 1)) h0
  simp [h.symm] at e

private theorem eval_aeval_eq {F : Fin 8 → MvPolynomial (Fin 11) K} (z : Fin 11 → K)
    (p : MvPolynomial (Fin 8) K) :
    eval z (aeval F p) = eval (fun j ↦ eval z (F j)) p :=
  eval_aeval11 z F p

/-- Generic nonvanishing of a lower-face slope polynomial when shifting one level-one slot `k`. -/
private theorem slope_poly_ne_zero [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (E : ExitData R) (hl7 : E.lam 7 = 0) {F : Fin 8 → MvPolynomial (Fin 11) K}
    {k : Fin 8} (hk : k = 1 ∨ k = 2 ∨ k = 3) (_hlam : E.lam k ≠ 0)
    (hspec : ∃ (z : Fin 11 → K) (a : Fin 3 → K) (t : K),
      t ≠ a 1 ∧ eval a (E.eD * E.lam k) ≠ 0 ∧
      (fun j ↦ eval z (F j)) = update (loPt (a 0) (a 1) (a 2) 0) k t) :
    aeval F (pderiv 7 R) ≠ 0 := by
  obtain ⟨z, a, t, hta, ha, hz⟩ := hspec
  intro h0
  have e := congrArg (eval z) h0
  rw [eval_aeval_eq, hz, eval_pderiv7_shift hR E hl7 a hk t, map_zero] at e
  rw [map_mul] at ha
  exact mul_ne_zero (sub_ne_zero.mpr hta) ha e

/-- Generic specialization witness for `slope_poly_ne_zero`. -/
private theorem exists_shift_witness [Infinite K] {R : MvPolynomial (Fin 8) K} (E : ExitData R)
    (hD : E.eD ≠ 0) {k : Fin 8} (hlam : E.lam k ≠ 0) :
    ∃ (a : Fin 3 → K) (t : K), t ≠ a 1 ∧ eval a (E.eD * E.lam k) ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_eval_ne_zero (mul_ne_zero hD hlam)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({a 1} : Finset K)
  exact ⟨a, t, fun h ↦ ht (by simp [h]), ha⟩

private theorem solve_evalP_eq {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (f : Fin 8 → K) :
    solve (evalP R) f = -eval (update f 7 0) (zs 7 R) / eval (update f 7 0) (pderiv 7 R) := by
  rw [solve, slope_evalP_eq hR]
  congr 1
  rw [evalP]
  obtain ⟨he, -⟩ := (aff_of_degreeOf_le (hR 7)).eq
  have e := congrArg (eval (update f 7 0)) he
  simp only [map_add, map_mul, eval_X, update_self, zero_mul, zero_add] at e
  rw [e]

private theorem eval_pderiv7_update7 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (f : Fin 8 → K)
    (t : K) : eval (update f 7 t) (pderiv 7 R) = eval f (pderiv 7 R) := by
  obtain ⟨-, h7⟩ := (aff_of_degreeOf_le (hR 7)).eq
  exact eval_congr_vars8 fun i hi ↦ update_of_ne (by rintro rfl; exact h7 hi) _ _

private theorem eval_zs7_update7 {R : MvPolynomial (Fin 8) K} (f : Fin 8 → K) (t : K) :
    eval (update f 7 t) (zs 7 R) = eval f (zs 7 R) :=
  eval_congr_vars8 fun i hi ↦ update_of_ne (by rintro rfl; exact notMem_vars_zs_self 7 R hi) _ _

end Helpers

section CloseV

/-! ## The three slot closures (`v = 1, 2, 3`) -/

private theorem close_v1 [CharZero K] {R w : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hga : GenericAgree (evalP R)) (E : ExitData R) (hD : E.eD ≠ 0) (hl7 : E.lam 7 = 0)
    (hl2 : E.lam 2 ≠ 0) (hl3 : E.lam 3 ≠ 0) {m : Fin 4 → K} (hm : mobDet m ≠ 0)
    (hW : (C (m 0) + C (m 1) * X 1) * R = pderiv 7 R * nV m 1 + (X 2 - X 1) * (X 3 - X 1) * w) :
    False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set F0 : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 1, X 1, X 3, X 5, X 6, X 6, 0]
  set F1 : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 1, X 1, X 4, X 5, X 7, X 7, 0]
  set F2 : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 1, X 3, X 4, X 6, X 7, X 10, 0]
  set D0 : MvPolynomial (Fin 11) K := aeval F0 (pderiv 7 R)
  set D1 : MvPolynomial (Fin 11) K := aeval F1 (pderiv 7 R)
  set D2 : MvPolynomial (Fin 11) K := aeval F2 (pderiv 7 R)
  set B2 : MvPolynomial (Fin 11) K := aeval F2 (zs 7 R)
  have hD0_ne : D0 ≠ 0 := by
    refine slope_poly_ne_zero hR E hl7 (k := 3) (Or.inr (Or.inr rfl)) hl3 ?_
    obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl3
    refine ⟨![a 0, a 1, 0, t, 0, a 2, a 2, 0, 0, 0, 0], a, t, ht, ha, ?_⟩
    funext j; fin_cases j <;> simp [F0, loPt, update]
  have hD1_ne : D1 ≠ 0 := by
    refine slope_poly_ne_zero hR E hl7 (k := 3) (Or.inr (Or.inr rfl)) hl3 ?_
    obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl3
    refine ⟨![a 0, a 1, 0, 0, t, a 2, 0, a 2, 0, 0, 0], a, t, ht, ha, ?_⟩
    funext j; fin_cases j <;> simp [F1, loPt, update]
  have hD2_ne : D2 ≠ 0 := by
    refine slope_poly_ne_zero hR E hl7 (k := 3) (Or.inr (Or.inr rfl)) hl3 ?_
    obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl3
    refine ⟨![a 0, a 1, 0, a 1, t, 0, a 2, a 2, 0, 0, a 2], a, t, ht, ha, ?_⟩
    funext j; fin_cases j <;> simp [F2, loPt, update]
  set g1 : MvPolynomial (Fin 11) K := C (m 0) + C (m 1) * X 1
  set n1 : MvPolynomial (Fin 11) K := -(C (m 2) + C (m 3) * X 1)
  set L2 : Fin 8 → MvPolynomial (Fin 11) K := ![X 3, X 6, X 6, X 10, n1, -B2, -B2, 0]
  set U2 : Fin 8 → MvPolynomial (Fin 11) K := ![1, 1, 1, 1, g1, D2, D2, 1]
  set L3 : Fin 8 → MvPolynomial (Fin 11) K := ![X 4, X 7, X 7, X 10, n1, -B2, -B2, 0]
  set U3 : Fin 8 → MvPolynomial (Fin 11) K := ![1, 1, 1, 1, g1, D2, D2, 1]
  set N2 : MvPolynomial (Fin 11) K := clearU (pderiv 7 R) L2 U2
  set N3 : MvPolynomial (Fin 11) K := clearU (pderiv 7 R) L3 U3
  have hN2_ne : N2 ≠ 0 := by
    set F2s : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 1, X 3, X 1, X 6, X 7, X 10, 0]
    set D2s : MvPolynomial (Fin 11) K := aeval F2s (pderiv 7 R)
    have hD2s_ne : D2s ≠ 0 := by
      refine slope_poly_ne_zero hR E hl7 (k := 2) (Or.inr (Or.inl rfl)) hl2 ?_
      obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl2
      refine ⟨![a 0, a 1, 0, t, 0, 0, a 2, a 2, 0, 0, a 2], a, t, ht, ha, ?_⟩
      funext j; fin_cases j <;> simp [F2s, loPt, update]
    have hC3_ne : clear3 (E.eD * E.lam 3) 3 6 1 m ≠ 0 :=
      clear3_ne_zero (mul_ne_zero hD hl3) (by decide) (by decide) (by decide) hm
    obtain ⟨z0, hz0⟩ := exists_eval_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hD2s_ne hC3_ne) (X11_sub_ne_zero' (i := 10) (j := 6) (by decide)))
        (gam11_ne_zero' hm 1))
    simp only [map_mul, map_sub, eval_X, ne_eq, mul_eq_zero, not_or] at hz0
    obtain ⟨⟨⟨hD2s_z, hC3_z⟩, h106⟩, hg1_z⟩ := hz0
    set z : Fin 11 → K := update z0 4 (z0 1)
    have hzf2 : (fun j ↦ eval z (F2 j)) = (fun j ↦ eval z0 (F2s j)) := by
      funext j; fin_cases j <;> simp [F2, F2s, z, update]
    have hD2z : eval z D2 ≠ 0 := by
      rw [eval_aeval_eq, hzf2, ← eval_aeval_eq]; exact hD2s_z
    have hg1z : m 0 + m 1 * z 1 ≠ 0 := by simpa [g1, z] using hg1_z
    have hy2 : -eval z B2 / eval z D2 = psiV m (z 1) := by
      have hf2 : (fun j ↦ eval z (F2 j)) = update (fun j ↦ eval z (F2 j)) 7 0 := by
        funext j; fin_cases j <;> simp [F2, update]
      have hsl : slope (evalP R) (fun j ↦ eval z (F2 j)) ≠ 0 := by
        rw [slope_evalP_eq hR, ← hf2, ← eval_aeval_eq]; exact hD2z
      have hsol := solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide)
        (fun j ↦ eval z (F2 j)) (Or.inr (by simp [F2, z])) hsl (by simpa [F2] using hg1z)
      rw [solve_evalP_eq hR, ← hf2, ← eval_aeval_eq, ← eval_aeval_eq] at hsol
      simpa [F2, B2, D2] using hsol
    intro h0
    have e := congrArg (eval z) h0
    have hUz : ∀ k, eval z (U2 k) ≠ 0 := fun k ↦ by
      fin_cases k <;> simp [U2, g1, hg1z, hD2z]
    rw [eval_clearU (polyMA_pderiv7 hR) L2 U2 z hUz, map_zero] at e
    have hpt : (fun k ↦ eval z (L2 k) / eval z (U2 k)) =
        update (loPt (z 3) (z 6) (psiV m (z 1)) 0) 3 (z 10) := by
      funext k; fin_cases k <;> simp [L2, U2, g1, n1, psiV, loPt, update, hy2]
    have hev := eval_pderiv7_shift hR E hl7 ![z 3, z 6, psiV m (z 1)] (Or.inr (Or.inr rfl)) (z 10)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
    rw [hpt, hev] at e
    have hprod_ne : (∏ k : Fin 8, eval z (U2 k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hUz k
    have hsh_ne : (z 10 - z 6) * (eval ![z 3, z 6, psiV m (z 1)] E.eD *
        eval ![z 3, z 6, psiV m (z 1)] (E.lam 3)) ≠ 0 := by
      have hc := hC3_z
      rw [eval_clear3 (E.eD * E.lam 3) 3 6 1 m z0 (by simpa [g1] using hg1_z)] at hc
      have h36 : eval ![z 3, z 6, psiV m (z 1)] (E.eD * E.lam 3) ≠ 0 := by
        simpa [z] using right_ne_zero_of_mul hc
      rw [map_mul] at h36
      exact mul_ne_zero (by simpa [z] using sub_ne_zero.mpr h106) h36
    exact mul_ne_zero hprod_ne hsh_ne e
  have hN3_ne : N3 ≠ 0 := by
    set F2s : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 1, X 1, X 4, X 6, X 7, X 10, 0]
    set D2s : MvPolynomial (Fin 11) K := aeval F2s (pderiv 7 R)
    have hD2s_ne : D2s ≠ 0 := by
      refine slope_poly_ne_zero hR E hl7 (k := 3) (Or.inr (Or.inr rfl)) hl3 ?_
      obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl3
      refine ⟨![a 0, a 1, 0, 0, t, 0, a 2, a 2, 0, 0, a 2], a, t, ht, ha, ?_⟩
      funext j; fin_cases j <;> simp [F2s, loPt, update]
    have hC3_ne : clear3 (E.eD * E.lam 3) 4 7 1 m ≠ 0 :=
      clear3_ne_zero (mul_ne_zero hD hl3) (by decide) (by decide) (by decide) hm
    obtain ⟨z0, hz0⟩ := exists_eval_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hD2s_ne hC3_ne) (X11_sub_ne_zero' (i := 10) (j := 7) (by decide)))
        (gam11_ne_zero' hm 1))
    simp only [map_mul, map_sub, eval_X, ne_eq, mul_eq_zero, not_or] at hz0
    obtain ⟨⟨⟨hD2s_z, hC3_z⟩, h107⟩, hg1_z⟩ := hz0
    set z : Fin 11 → K := update z0 3 (z0 1)
    have hzf2 : (fun j ↦ eval z (F2 j)) = (fun j ↦ eval z0 (F2s j)) := by
      funext j; fin_cases j <;> simp [F2, F2s, z, update]
    have hD2z : eval z D2 ≠ 0 := by
      rw [eval_aeval_eq, hzf2, ← eval_aeval_eq]; exact hD2s_z
    have hg1z : m 0 + m 1 * z 1 ≠ 0 := by simpa [g1, z] using hg1_z
    have hy2 : -eval z B2 / eval z D2 = psiV m (z 1) := by
      have hf2 : (fun j ↦ eval z (F2 j)) = update (fun j ↦ eval z (F2 j)) 7 0 := by
        funext j; fin_cases j <;> simp [F2, update]
      have hsl : slope (evalP R) (fun j ↦ eval z (F2 j)) ≠ 0 := by
        rw [slope_evalP_eq hR, ← hf2, ← eval_aeval_eq]; exact hD2z
      have hsol := solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide)
        (fun j ↦ eval z (F2 j)) (Or.inl (by simp [F2, z])) hsl (by simpa [F2] using hg1z)
      rw [solve_evalP_eq hR, ← hf2, ← eval_aeval_eq, ← eval_aeval_eq] at hsol
      simpa [F2, B2, D2] using hsol
    intro h0
    have e := congrArg (eval z) h0
    have hUz : ∀ k, eval z (U3 k) ≠ 0 := fun k ↦ by
      fin_cases k <;> simp [U3, g1, hg1z, hD2z]
    rw [eval_clearU (polyMA_pderiv7 hR) L3 U3 z hUz, map_zero] at e
    have hpt : (fun k ↦ eval z (L3 k) / eval z (U3 k)) =
        update (loPt (z 4) (z 7) (psiV m (z 1)) 0) 3 (z 10) := by
      funext k; fin_cases k <;> simp [L3, U3, g1, n1, psiV, loPt, update, hy2]
    have hev := eval_pderiv7_shift hR E hl7 ![z 4, z 7, psiV m (z 1)] (Or.inr (Or.inr rfl)) (z 10)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
    rw [hpt, hev] at e
    have hprod_ne : (∏ k : Fin 8, eval z (U3 k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hUz k
    have hsh_ne : (z 10 - z 7) * (eval ![z 4, z 7, psiV m (z 1)] E.eD *
        eval ![z 4, z 7, psiV m (z 1)] (E.lam 3)) ≠ 0 := by
      have hc := hC3_z
      rw [eval_clear3 (E.eD * E.lam 3) 4 7 1 m z0 (by simpa [g1] using hg1_z)] at hc
      have h47 : eval ![z 4, z 7, psiV m (z 1)] (E.eD * E.lam 3) ≠ 0 := by
        simpa [z] using right_ne_zero_of_mul hc
      rw [map_mul] at h47
      exact mul_ne_zero (by simpa [z] using sub_ne_zero.mpr h107) h47
    exact mul_ne_zero hprod_ne hsh_ne e
  set G : MvPolynomial (Fin 11) K :=
    D0 * D1 * D2 * N2 * N3 * (X 6 - X 7) * g1 * (C (m 0) + C (m 1) * X 6) * (C (m 0) + C (m 1) * X 7)
  have hG_ne : G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hD0_ne hD1_ne) hD2_ne) hN2_ne) hN3_ne) (X11_sub_ne_zero' (by decide)))
      (gam11_ne_zero' hm 1)) (gam11_ne_zero' hm 6)) (gam11_ne_zero' hm 7)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero hG_ne
  simp only [G, g1, map_mul, map_sub, map_add, eval_C, eval_X, ne_eq, mul_eq_zero, not_or] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hD0z, hD1z⟩, hD2z⟩, hN2z⟩, hN3z⟩, h67⟩, hg1z⟩, hg6z⟩, hg7z⟩ := hz
  set y : Fin 11 → K := ![z 0, z 1, z 1, z 3, z 4, z 5, z 6, z 7, z 6, z 7, z 10]
  have hlf0 : update ((initialOfCoords y).lowerFace 0) 7 0 = fun j ↦ eval z (F0 j) := by
    funext j; fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₁₂₃, face, initialOfCoords, y, F0, update]
  have hlf1 : update ((initialOfCoords y).lowerFace 1) 7 0 = fun j ↦ eval z (F1 j) := by
    funext j; fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, initialOfCoords, y, F1, update]
  have hlf2 : update ((initialOfCoords y).lowerFace 2) 7 0 = fun j ↦ eval z (F2 j) := by
    funext j; fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₁₃₄, face, initialOfCoords, y, F2, update]
  have hlf3 : update ((initialOfCoords y).lowerFace 3) 7 0 = fun j ↦ eval z (F2 j) := by
    funext j; fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₂₃₄, face, initialOfCoords, y, F2, update]
  have hl_ne : ∀ ℓ, slope (evalP R) ((initialOfCoords y).lowerFace ℓ) ≠ 0 := fun ℓ ↦ by
    rw [slope_evalP_eq hR]
    match ℓ with
    | 0 => rw [hlf0, ← eval_aeval_eq]; exact hD0z
    | 1 => rw [hlf1, ← eval_aeval_eq]; exact hD1z
    | 2 => rw [hlf2, ← eval_aeval_eq]; exact hD2z
    | 3 => rw [hlf3, ← eval_aeval_eq]; exact hD2z
  have hy0 : (initialOfCoords y).x₁₂₃ (evalP R) = psiV m (z 1) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inl rfl) (hl_ne 0)
      (by simpa [Initial.faceLower₁₂₃, face, initialOfCoords, y] using hg1z)
  have hy1 : (initialOfCoords y).x₁₂₄ (evalP R) = psiV m (z 1) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inl rfl) (hl_ne 1)
      (by simpa [Initial.faceLower₁₂₄, face, initialOfCoords, y] using hg1z)
  have hy2 : (initialOfCoords y).x₁₃₄ (evalP R) = -eval z B2 / eval z D2 := by
    change solve (evalP R) ((initialOfCoords y).lowerFace 2) = _
    rw [solve_evalP_eq hR, hlf2, ← eval_aeval_eq, ← eval_aeval_eq]
  have hy3 : (initialOfCoords y).x₂₃₄ (evalP R) = -eval z B2 / eval z D2 := by
    change solve (evalP R) ((initialOfCoords y).lowerFace 3) = _
    rw [solve_evalP_eq hR, hlf3, ← eval_aeval_eq, ← eval_aeval_eq]
  have hu2_eq : update ((initialOfCoords y).upperFace (evalP R) 2) 7 0 =
      fun k ↦ eval z (L2 k) / eval z (U2 k) := by
    simp only [Initial.upperFace, Initial.faceUpper₃, hy0, hy2, hy3]
    funext k; fin_cases k <;> simp [face, initialOfCoords, y, L2, U2, g1, n1, psiV, update]
  have hu3_eq : update ((initialOfCoords y).upperFace (evalP R) 3) 7 0 =
      fun k ↦ eval z (L3 k) / eval z (U3 k) := by
    simp only [Initial.upperFace, Initial.faceUpper₄, hy1, hy2, hy3]
    funext k; fin_cases k <;> simp [face, initialOfCoords, y, L3, U3, g1, n1, psiV, update]
  have hu2_ne : slope (evalP R) ((initialOfCoords y).upperFace (evalP R) 2) ≠ 0 := by
    rw [slope_evalP_eq hR, hu2_eq]
    intro h0
    have hUz : ∀ k, eval z (U2 k) ≠ 0 := fun k ↦ by fin_cases k <;> simp [U2, g1, hg1z, hD2z]
    have e := eval_clearU (polyMA_pderiv7 hR) L2 U2 z hUz
    rw [h0, mul_zero] at e; exact hN2z e
  have hu3_ne : slope (evalP R) ((initialOfCoords y).upperFace (evalP R) 3) ≠ 0 := by
    rw [slope_evalP_eq hR, hu3_eq]
    intro h0
    have hUz : ∀ k, eval z (U3 k) ≠ 0 := fun k ↦ by fin_cases k <;> simp [U3, g1, hg1z, hD2z]
    have e := eval_clearU (polyMA_pderiv7 hR) L3 U3 z hUz
    rw [h0, mul_zero] at e; exact hN3z e
  exact false_of_two_upper hR hga hm hW (by decide) (by decide) (by decide) y 2 3
    hl_ne hu2_ne hu3_ne (Or.inl rfl) (Or.inl rfl) hg6z hg7z (sub_ne_zero.mp h67)

private theorem close_v2 [CharZero K] {R w : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hga : GenericAgree (evalP R)) (E : ExitData R) (hD : E.eD ≠ 0) (hl7 : E.lam 7 = 0)
    (hl1 : E.lam 1 ≠ 0) (hl3 : E.lam 3 ≠ 0) {m : Fin 4 → K} (hm : mobDet m ≠ 0)
    (hW : (C (m 0) + C (m 1) * X 2) * R = pderiv 7 R * nV m 2 + (X 1 - X 2) * (X 3 - X 2) * w) :
    False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set F0 : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 1, X 2, X 2, X 6, X 6, X 8, 0]
  set F1 : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 1, X 2, X 4, X 6, X 7, X 9, 0]
  set F3 : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 2, X 2, X 4, X 8, X 9, X 9, 0]
  set D0 : MvPolynomial (Fin 11) K := aeval F0 (pderiv 7 R)
  set D1 : MvPolynomial (Fin 11) K := aeval F1 (pderiv 7 R)
  set D3 : MvPolynomial (Fin 11) K := aeval F3 (pderiv 7 R)
  set B1 : MvPolynomial (Fin 11) K := aeval F1 (zs 7 R)
  have hD0_ne : D0 ≠ 0 := by
    refine slope_poly_ne_zero hR E hl7 (k := 1) (Or.inl rfl) hl1 ?_
    obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl1
    refine ⟨![a 0, t, a 1, 0, 0, 0, a 2, 0, a 2, 0, 0], a, t, ht, ha, ?_⟩
    funext j; fin_cases j <;> simp [F0, loPt, update]
  have hD3_ne : D3 ≠ 0 := by
    refine slope_poly_ne_zero hR E hl7 (k := 3) (Or.inr (Or.inr rfl)) hl3 ?_
    obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl3
    refine ⟨![a 0, 0, a 1, 0, t, 0, 0, 0, a 2, a 2, 0], a, t, ht, ha, ?_⟩
    funext j; fin_cases j <;> simp [F3, loPt, update]
  have hD1_ne : D1 ≠ 0 := by
    refine slope_poly_ne_zero hR E hl7 (k := 3) (Or.inr (Or.inr rfl)) hl3 ?_
    obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl3
    refine ⟨![a 0, a 1, a 1, 0, t, 0, a 2, a 2, 0, a 2, 0], a, t, ht, ha, ?_⟩
    funext j; fin_cases j <;> simp [F1, loPt, update]
  set g2 : MvPolynomial (Fin 11) K := C (m 0) + C (m 1) * X 2
  set n2 : MvPolynomial (Fin 11) K := -(C (m 2) + C (m 3) * X 2)
  set L0 : Fin 8 → MvPolynomial (Fin 11) K := ![X 1, X 6, X 6, X 7, n2, -B1, -B1, 0]
  set U0 : Fin 8 → MvPolynomial (Fin 11) K := ![1, 1, 1, 1, g2, D1, D1, 1]
  set L3 : Fin 8 → MvPolynomial (Fin 11) K := ![X 4, X 7, X 9, X 9, -B1, -B1, n2, 0]
  set U3 : Fin 8 → MvPolynomial (Fin 11) K := ![1, 1, 1, 1, D1, D1, g2, 1]
  set N0 : MvPolynomial (Fin 11) K := clearU (pderiv 7 R) L0 U0
  set N3 : MvPolynomial (Fin 11) K := clearU (pderiv 7 R) L3 U3
  have hN0_ne : N0 ≠ 0 := by
    set F1s : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 1, X 2, X 2, X 6, X 7, X 9, 0]
    set D1s : MvPolynomial (Fin 11) K := aeval F1s (pderiv 7 R)
    have hD1s_ne : D1s ≠ 0 := by
      refine slope_poly_ne_zero hR E hl7 (k := 1) (Or.inl rfl) hl1 ?_
      obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl1
      refine ⟨![a 0, t, a 1, 0, 0, 0, a 2, a 2, 0, a 2, 0], a, t, ht, ha, ?_⟩
      funext j; fin_cases j <;> simp [F1s, loPt, update]
    have hC3_ne : clear3 (E.eD * E.lam 3) 1 6 2 m ≠ 0 :=
      clear3_ne_zero (mul_ne_zero hD hl3) (by decide) (by decide) (by decide) hm
    obtain ⟨z0, hz0⟩ := exists_eval_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hD1s_ne hC3_ne) (X11_sub_ne_zero' (i := 7) (j := 6) (by decide)))
        (gam11_ne_zero' hm 2))
    simp only [map_mul, map_sub, eval_X, ne_eq, mul_eq_zero, not_or] at hz0
    obtain ⟨⟨⟨hD1s_z, hC3_z⟩, h76⟩, hg2_z⟩ := hz0
    set z : Fin 11 → K := update z0 4 (z0 2)
    have hzf1 : (fun j ↦ eval z (F1 j)) = (fun j ↦ eval z0 (F1s j)) := by
      funext j; fin_cases j <;> simp [F1, F1s, z, update]
    have hD1z : eval z D1 ≠ 0 := by
      rw [eval_aeval_eq, hzf1, ← eval_aeval_eq]; exact hD1s_z
    have hg2z : m 0 + m 1 * z 2 ≠ 0 := by simpa [g2, z] using hg2_z
    have hy1 : -eval z B1 / eval z D1 = psiV m (z 2) := by
      have hf1 : (fun j ↦ eval z (F1 j)) = update (fun j ↦ eval z (F1 j)) 7 0 := by
        funext j; fin_cases j <;> simp [F1, update]
      have hsl : slope (evalP R) (fun j ↦ eval z (F1 j)) ≠ 0 := by
        rw [slope_evalP_eq hR, ← hf1, ← eval_aeval_eq]; exact hD1z
      have hsol := solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide)
        (fun j ↦ eval z (F1 j)) (Or.inr (by simp [F1, z])) hsl (by simpa [F1] using hg2z)
      rw [solve_evalP_eq hR, ← hf1, ← eval_aeval_eq, ← eval_aeval_eq] at hsol
      simpa [F1, B1, D1] using hsol
    intro h0
    have e := congrArg (eval z) h0
    have hUz : ∀ k, eval z (U0 k) ≠ 0 := fun k ↦ by fin_cases k <;> simp [U0, g2, hg2z, hD1z]
    rw [eval_clearU (polyMA_pderiv7 hR) L0 U0 z hUz, map_zero] at e
    have hpt : (fun k ↦ eval z (L0 k) / eval z (U0 k)) =
        update (loPt (z 1) (z 6) (psiV m (z 2)) 0) 3 (z 7) := by
      funext k; fin_cases k <;> simp [L0, U0, g2, n2, psiV, loPt, update, hy1]
    have hev := eval_pderiv7_shift hR E hl7 ![z 1, z 6, psiV m (z 2)] (Or.inr (Or.inr rfl)) (z 7)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
    rw [hpt, hev] at e
    have hprod_ne : (∏ k : Fin 8, eval z (U0 k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hUz k
    have hsh_ne : (z 7 - z 6) * (eval ![z 1, z 6, psiV m (z 2)] E.eD *
        eval ![z 1, z 6, psiV m (z 2)] (E.lam 3)) ≠ 0 := by
      have hc := hC3_z
      rw [eval_clear3 (E.eD * E.lam 3) 1 6 2 m z0 (by simpa [g2] using hg2_z)] at hc
      have h16 : eval ![z 1, z 6, psiV m (z 2)] (E.eD * E.lam 3) ≠ 0 := by
        simpa [z] using right_ne_zero_of_mul hc
      rw [map_mul] at h16
      exact mul_ne_zero (by simpa [z] using sub_ne_zero.mpr h76) h16
    exact mul_ne_zero hprod_ne hsh_ne e
  have hN3_ne : N3 ≠ 0 := by
    set F1s : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 2, X 2, X 4, X 6, X 7, X 9, 0]
    set D1s : MvPolynomial (Fin 11) K := aeval F1s (pderiv 7 R)
    have hD1s_ne : D1s ≠ 0 := by
      refine slope_poly_ne_zero hR E hl7 (k := 3) (Or.inr (Or.inr rfl)) hl3 ?_
      obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl3
      refine ⟨![a 0, 0, a 1, 0, t, 0, a 2, a 2, 0, a 2, 0], a, t, ht, ha, ?_⟩
      funext j; fin_cases j <;> simp [F1s, loPt, update]
    have hC1_ne : clear3 (E.eD * E.lam 1) 4 9 2 m ≠ 0 :=
      clear3_ne_zero (mul_ne_zero hD hl1) (by decide) (by decide) (by decide) hm
    obtain ⟨z0, hz0⟩ := exists_eval_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hD1s_ne hC1_ne) (X11_sub_ne_zero' (i := 7) (j := 9) (by decide)))
        (gam11_ne_zero' hm 2))
    simp only [map_mul, map_sub, eval_X, ne_eq, mul_eq_zero, not_or] at hz0
    obtain ⟨⟨⟨hD1s_z, hC1_z⟩, h79⟩, hg2_z⟩ := hz0
    set z : Fin 11 → K := update z0 1 (z0 2)
    have hzf1 : (fun j ↦ eval z (F1 j)) = (fun j ↦ eval z0 (F1s j)) := by
      funext j; fin_cases j <;> simp [F1, F1s, z, update]
    have hD1z : eval z D1 ≠ 0 := by
      rw [eval_aeval_eq, hzf1, ← eval_aeval_eq]; exact hD1s_z
    have hg2z : m 0 + m 1 * z 2 ≠ 0 := by simpa [g2, z] using hg2_z
    have hy1 : -eval z B1 / eval z D1 = psiV m (z 2) := by
      have hf1 : (fun j ↦ eval z (F1 j)) = update (fun j ↦ eval z (F1 j)) 7 0 := by
        funext j; fin_cases j <;> simp [F1, update]
      have hsl : slope (evalP R) (fun j ↦ eval z (F1 j)) ≠ 0 := by
        rw [slope_evalP_eq hR, ← hf1, ← eval_aeval_eq]; exact hD1z
      have hsol := solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide)
        (fun j ↦ eval z (F1 j)) (Or.inl (by simp [F1, z])) hsl (by simpa [F1] using hg2z)
      rw [solve_evalP_eq hR, ← hf1, ← eval_aeval_eq, ← eval_aeval_eq] at hsol
      simpa [F1, B1, D1] using hsol
    intro h0
    have e := congrArg (eval z) h0
    have hUz : ∀ k, eval z (U3 k) ≠ 0 := fun k ↦ by fin_cases k <;> simp [U3, g2, hg2z, hD1z]
    rw [eval_clearU (polyMA_pderiv7 hR) L3 U3 z hUz, map_zero] at e
    have hpt : (fun k ↦ eval z (L3 k) / eval z (U3 k)) =
        update (loPt (z 4) (z 9) (psiV m (z 2)) 0) 1 (z 7) := by
      funext k; fin_cases k <;> simp [L3, U3, g2, n2, psiV, loPt, update, hy1]
    have hev := eval_pderiv7_shift hR E hl7 ![z 4, z 9, psiV m (z 2)] (Or.inl rfl) (z 7)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
    rw [hpt, hev] at e
    have hprod_ne : (∏ k : Fin 8, eval z (U3 k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hUz k
    have hsh_ne : (z 7 - z 9) * (eval ![z 4, z 9, psiV m (z 2)] E.eD *
        eval ![z 4, z 9, psiV m (z 2)] (E.lam 1)) ≠ 0 := by
      have hc := hC1_z
      rw [eval_clear3 (E.eD * E.lam 1) 4 9 2 m z0 (by simpa [g2] using hg2_z)] at hc
      have h49 : eval ![z 4, z 9, psiV m (z 2)] (E.eD * E.lam 1) ≠ 0 := by
        simpa [z] using right_ne_zero_of_mul hc
      rw [map_mul] at h49
      exact mul_ne_zero (by simpa [z] using sub_ne_zero.mpr h79) h49
    exact mul_ne_zero hprod_ne hsh_ne e
  set G : MvPolynomial (Fin 11) K :=
    D0 * D1 * D3 * N0 * N3 * (X 6 - X 9) * g2 * (C (m 0) + C (m 1) * X 6) * (C (m 0) + C (m 1) * X 9)
  have hG_ne : G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hD0_ne hD1_ne) hD3_ne) hN0_ne) hN3_ne) (X11_sub_ne_zero' (by decide)))
      (gam11_ne_zero' hm 2)) (gam11_ne_zero' hm 6)) (gam11_ne_zero' hm 9)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero hG_ne
  simp only [G, g2, map_mul, map_sub, map_add, eval_C, eval_X, ne_eq, mul_eq_zero, not_or] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hD0z, hD1z⟩, hD3z⟩, hN0z⟩, hN3z⟩, h69⟩, hg2z⟩, hg6z⟩, hg9z⟩ := hz
  set y : Fin 11 → K := ![z 0, z 1, z 2, z 2, z 4, z 6, z 6, z 7, z 8, z 9, z 9]
  have hlf0 : update ((initialOfCoords y).lowerFace 0) 7 0 = fun j ↦ eval z (F0 j) := by
    funext j; fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₁₂₃, face, initialOfCoords, y, F0, update]
  have hlf1 : update ((initialOfCoords y).lowerFace 1) 7 0 = fun j ↦ eval z (F1 j) := by
    funext j; fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, initialOfCoords, y, F1, update]
  have hlf2 : update ((initialOfCoords y).lowerFace 2) 7 0 = fun j ↦ eval z (F1 j) := by
    funext j; fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₁₃₄, face, initialOfCoords, y, F1, update]
  have hlf3 : update ((initialOfCoords y).lowerFace 3) 7 0 = fun j ↦ eval z (F3 j) := by
    funext j; fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₂₃₄, face, initialOfCoords, y, F3, update]
  have hl_ne : ∀ ℓ, slope (evalP R) ((initialOfCoords y).lowerFace ℓ) ≠ 0 := fun ℓ ↦ by
    rw [slope_evalP_eq hR]
    match ℓ with
    | 0 => rw [hlf0, ← eval_aeval_eq]; exact hD0z
    | 1 => rw [hlf1, ← eval_aeval_eq]; exact hD1z
    | 2 => rw [hlf2, ← eval_aeval_eq]; exact hD1z
    | 3 => rw [hlf3, ← eval_aeval_eq]; exact hD3z
  have hy0 : (initialOfCoords y).x₁₂₃ (evalP R) = psiV m (z 2) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inr rfl) (hl_ne 0)
      (by simpa [Initial.faceLower₁₂₃, face, initialOfCoords, y] using hg2z)
  have hy3 : (initialOfCoords y).x₂₃₄ (evalP R) = psiV m (z 2) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inl rfl) (hl_ne 3)
      (by simpa [Initial.faceLower₂₃₄, face, initialOfCoords, y] using hg2z)
  have hy1 : (initialOfCoords y).x₁₂₄ (evalP R) = -eval z B1 / eval z D1 := by
    change solve (evalP R) ((initialOfCoords y).lowerFace 1) = _
    rw [solve_evalP_eq hR, hlf1, ← eval_aeval_eq, ← eval_aeval_eq]
  have hy2 : (initialOfCoords y).x₁₃₄ (evalP R) = -eval z B1 / eval z D1 := by
    change solve (evalP R) ((initialOfCoords y).lowerFace 2) = _
    rw [solve_evalP_eq hR, hlf2, ← eval_aeval_eq, ← eval_aeval_eq]
  have hu0_eq : update ((initialOfCoords y).upperFace (evalP R) 0) 7 0 =
      fun k ↦ eval z (L0 k) / eval z (U0 k) := by
    simp only [Initial.upperFace, Initial.faceUpper₁, hy0, hy1, hy2]
    funext k; fin_cases k <;> simp [face, initialOfCoords, y, L0, U0, g2, n2, psiV, update]
  have hu3_eq : update ((initialOfCoords y).upperFace (evalP R) 3) 7 0 =
      fun k ↦ eval z (L3 k) / eval z (U3 k) := by
    simp only [Initial.upperFace, Initial.faceUpper₄, hy1, hy2, hy3]
    funext k; fin_cases k <;> simp [face, initialOfCoords, y, L3, U3, g2, n2, psiV, update]
  have hu0_ne : slope (evalP R) ((initialOfCoords y).upperFace (evalP R) 0) ≠ 0 := by
    rw [slope_evalP_eq hR, hu0_eq]
    intro h0
    have hUz : ∀ k, eval z (U0 k) ≠ 0 := fun k ↦ by fin_cases k <;> simp [U0, g2, hg2z, hD1z]
    have e := eval_clearU (polyMA_pderiv7 hR) L0 U0 z hUz
    rw [h0, mul_zero] at e; exact hN0z e
  have hu3_ne : slope (evalP R) ((initialOfCoords y).upperFace (evalP R) 3) ≠ 0 := by
    rw [slope_evalP_eq hR, hu3_eq]
    intro h0
    have hUz : ∀ k, eval z (U3 k) ≠ 0 := fun k ↦ by fin_cases k <;> simp [U3, g2, hg2z, hD1z]
    have e := eval_clearU (polyMA_pderiv7 hR) L3 U3 z hUz
    rw [h0, mul_zero] at e; exact hN3z e
  exact false_of_two_upper hR hga hm hW (by decide) (by decide) (by decide) y 0 3
    hl_ne hu0_ne hu3_ne (Or.inl rfl) (Or.inr rfl) hg6z hg9z (sub_ne_zero.mp h69)

private theorem close_v3 [CharZero K] {R w : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hga : GenericAgree (evalP R)) (E : ExitData R) (hD : E.eD ≠ 0) (hl7 : E.lam 7 = 0)
    (hl1 : E.lam 1 ≠ 0) (hl2 : E.lam 2 ≠ 0) {m : Fin 4 → K} (hm : mobDet m ≠ 0)
    (hW : (C (m 0) + C (m 1) * X 3) * R = pderiv 7 R * nV m 3 + (X 1 - X 3) * (X 2 - X 3) * w) :
    False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set F0 : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 1, X 2, X 4, X 5, X 7, X 9, 0]
  set F2 : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 1, X 4, X 4, X 7, X 7, X 10, 0]
  set F3 : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 2, X 4, X 4, X 9, X 9, X 10, 0]
  set D0 : MvPolynomial (Fin 11) K := aeval F0 (pderiv 7 R)
  set D2 : MvPolynomial (Fin 11) K := aeval F2 (pderiv 7 R)
  set D3 : MvPolynomial (Fin 11) K := aeval F3 (pderiv 7 R)
  set B0 : MvPolynomial (Fin 11) K := aeval F0 (zs 7 R)
  have hD2_ne : D2 ≠ 0 := by
    refine slope_poly_ne_zero hR E hl7 (k := 1) (Or.inl rfl) hl1 ?_
    obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl1
    refine ⟨![a 0, t, 0, 0, a 1, 0, 0, a 2, 0, 0, a 2], a, t, ht, ha, ?_⟩
    funext j; fin_cases j <;> simp [F2, loPt, update]
  have hD3_ne : D3 ≠ 0 := by
    refine slope_poly_ne_zero hR E hl7 (k := 1) (Or.inl rfl) hl1 ?_
    obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl1
    refine ⟨![a 0, 0, t, 0, a 1, 0, 0, 0, 0, a 2, a 2], a, t, ht, ha, ?_⟩
    funext j; fin_cases j <;> simp [F3, loPt, update]
  have hD0_ne : D0 ≠ 0 := by
    refine slope_poly_ne_zero hR E hl7 (k := 1) (Or.inl rfl) hl1 ?_
    obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl1
    refine ⟨![a 0, t, a 1, 0, a 1, a 2, 0, a 2, 0, a 2, 0], a, t, ht, ha, ?_⟩
    funext j; fin_cases j <;> simp [F0, loPt, update]
  set g4 : MvPolynomial (Fin 11) K := C (m 0) + C (m 1) * X 4
  set n4 : MvPolynomial (Fin 11) K := -(C (m 2) + C (m 3) * X 4)
  set L0 : Fin 8 → MvPolynomial (Fin 11) K := ![X 1, X 5, X 7, X 7, -B0, -B0, n4, 0]
  set U0 : Fin 8 → MvPolynomial (Fin 11) K := ![1, 1, 1, 1, D0, D0, g4, 1]
  set L1 : Fin 8 → MvPolynomial (Fin 11) K := ![X 2, X 5, X 9, X 9, -B0, -B0, n4, 0]
  set U1 : Fin 8 → MvPolynomial (Fin 11) K := ![1, 1, 1, 1, D0, D0, g4, 1]
  set N0 : MvPolynomial (Fin 11) K := clearU (pderiv 7 R) L0 U0
  set N1 : MvPolynomial (Fin 11) K := clearU (pderiv 7 R) L1 U1
  have hN0_ne : N0 ≠ 0 := by
    set F0s : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 1, X 4, X 4, X 5, X 7, X 9, 0]
    set D0s : MvPolynomial (Fin 11) K := aeval F0s (pderiv 7 R)
    have hD0s_ne : D0s ≠ 0 := by
      refine slope_poly_ne_zero hR E hl7 (k := 1) (Or.inl rfl) hl1 ?_
      obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl1
      refine ⟨![a 0, t, 0, 0, a 1, a 2, 0, a 2, 0, a 2, 0], a, t, ht, ha, ?_⟩
      funext j; fin_cases j <;> simp [F0s, loPt, update]
    have hC1_ne : clear3 (E.eD * E.lam 1) 1 7 4 m ≠ 0 :=
      clear3_ne_zero (mul_ne_zero hD hl1) (by decide) (by decide) (by decide) hm
    obtain ⟨z0, hz0⟩ := exists_eval_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hD0s_ne hC1_ne) (X11_sub_ne_zero' (i := 5) (j := 7) (by decide)))
        (gam11_ne_zero' hm 4))
    simp only [map_mul, map_sub, eval_X, ne_eq, mul_eq_zero, not_or] at hz0
    obtain ⟨⟨⟨hD0s_z, hC1_z⟩, h57⟩, hg4_z⟩ := hz0
    set z : Fin 11 → K := update z0 2 (z0 4)
    have hzf0 : (fun j ↦ eval z (F0 j)) = (fun j ↦ eval z0 (F0s j)) := by
      funext j; fin_cases j <;> simp [F0, F0s, z, update]
    have hD0z : eval z D0 ≠ 0 := by
      rw [eval_aeval_eq, hzf0, ← eval_aeval_eq]; exact hD0s_z
    have hg4z : m 0 + m 1 * z 4 ≠ 0 := by simpa [g4, z] using hg4_z
    have hy0 : -eval z B0 / eval z D0 = psiV m (z 4) := by
      have hf0 : (fun j ↦ eval z (F0 j)) = update (fun j ↦ eval z (F0 j)) 7 0 := by
        funext j; fin_cases j <;> simp [F0, update]
      have hsl : slope (evalP R) (fun j ↦ eval z (F0 j)) ≠ 0 := by
        rw [slope_evalP_eq hR, ← hf0, ← eval_aeval_eq]; exact hD0z
      have hsol := solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide)
        (fun j ↦ eval z (F0 j)) (Or.inr (by simp [F0, z])) hsl (by simpa [F0] using hg4z)
      rw [solve_evalP_eq hR, ← hf0, ← eval_aeval_eq, ← eval_aeval_eq] at hsol
      simpa [F0, B0, D0] using hsol
    intro h0
    have e := congrArg (eval z) h0
    have hUz : ∀ k, eval z (U0 k) ≠ 0 := fun k ↦ by fin_cases k <;> simp [U0, g4, hg4z, hD0z]
    rw [eval_clearU (polyMA_pderiv7 hR) L0 U0 z hUz, map_zero] at e
    have hpt : (fun k ↦ eval z (L0 k) / eval z (U0 k)) =
        update (loPt (z 1) (z 7) (psiV m (z 4)) 0) 1 (z 5) := by
      funext k; fin_cases k <;> simp [L0, U0, g4, n4, psiV, loPt, update, hy0]
    have hev := eval_pderiv7_shift hR E hl7 ![z 1, z 7, psiV m (z 4)] (Or.inl rfl) (z 5)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
    rw [hpt, hev] at e
    have hprod_ne : (∏ k : Fin 8, eval z (U0 k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hUz k
    have hsh_ne : (z 5 - z 7) * (eval ![z 1, z 7, psiV m (z 4)] E.eD *
        eval ![z 1, z 7, psiV m (z 4)] (E.lam 1)) ≠ 0 := by
      have hc := hC1_z
      rw [eval_clear3 (E.eD * E.lam 1) 1 7 4 m z0 (by simpa [g4] using hg4_z)] at hc
      have h17 : eval ![z 1, z 7, psiV m (z 4)] (E.eD * E.lam 1) ≠ 0 := by
        simpa [z] using right_ne_zero_of_mul hc
      rw [map_mul] at h17
      exact mul_ne_zero (by simpa [z] using sub_ne_zero.mpr h57) h17
    exact mul_ne_zero hprod_ne hsh_ne e
  have hN1_ne : N1 ≠ 0 := by
    set F0s : Fin 8 → MvPolynomial (Fin 11) K := ![X 0, X 4, X 2, X 4, X 5, X 7, X 9, 0]
    set D0s : MvPolynomial (Fin 11) K := aeval F0s (pderiv 7 R)
    have hD0s_ne : D0s ≠ 0 := by
      refine slope_poly_ne_zero hR E hl7 (k := 2) (Or.inr (Or.inl rfl)) hl2 ?_
      obtain ⟨a, t, ht, ha⟩ := exists_shift_witness E hD hl2
      refine ⟨![a 0, 0, t, 0, a 1, a 2, 0, a 2, 0, a 2, 0], a, t, ht, ha, ?_⟩
      funext j; fin_cases j <;> simp [F0s, loPt, update]
    have hC1_ne : clear3 (E.eD * E.lam 1) 2 9 4 m ≠ 0 :=
      clear3_ne_zero (mul_ne_zero hD hl1) (by decide) (by decide) (by decide) hm
    obtain ⟨z0, hz0⟩ := exists_eval_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hD0s_ne hC1_ne) (X11_sub_ne_zero' (i := 5) (j := 9) (by decide)))
        (gam11_ne_zero' hm 4))
    simp only [map_mul, map_sub, eval_X, ne_eq, mul_eq_zero, not_or] at hz0
    obtain ⟨⟨⟨hD0s_z, hC1_z⟩, h59⟩, hg4_z⟩ := hz0
    set z : Fin 11 → K := update z0 1 (z0 4)
    have hzf0 : (fun j ↦ eval z (F0 j)) = (fun j ↦ eval z0 (F0s j)) := by
      funext j; fin_cases j <;> simp [F0, F0s, z, update]
    have hD0z : eval z D0 ≠ 0 := by
      rw [eval_aeval_eq, hzf0, ← eval_aeval_eq]; exact hD0s_z
    have hg4z : m 0 + m 1 * z 4 ≠ 0 := by simpa [g4, z] using hg4_z
    have hy0 : -eval z B0 / eval z D0 = psiV m (z 4) := by
      have hf0 : (fun j ↦ eval z (F0 j)) = update (fun j ↦ eval z (F0 j)) 7 0 := by
        funext j; fin_cases j <;> simp [F0, update]
      have hsl : slope (evalP R) (fun j ↦ eval z (F0 j)) ≠ 0 := by
        rw [slope_evalP_eq hR, ← hf0, ← eval_aeval_eq]; exact hD0z
      have hsol := solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide)
        (fun j ↦ eval z (F0 j)) (Or.inl (by simp [F0, z])) hsl (by simpa [F0] using hg4z)
      rw [solve_evalP_eq hR, ← hf0, ← eval_aeval_eq, ← eval_aeval_eq] at hsol
      simpa [F0, B0, D0] using hsol
    intro h0
    have e := congrArg (eval z) h0
    have hUz : ∀ k, eval z (U1 k) ≠ 0 := fun k ↦ by fin_cases k <;> simp [U1, g4, hg4z, hD0z]
    rw [eval_clearU (polyMA_pderiv7 hR) L1 U1 z hUz, map_zero] at e
    have hpt : (fun k ↦ eval z (L1 k) / eval z (U1 k)) =
        update (loPt (z 2) (z 9) (psiV m (z 4)) 0) 1 (z 5) := by
      funext k; fin_cases k <;> simp [L1, U1, g4, n4, psiV, loPt, update, hy0]
    have hev := eval_pderiv7_shift hR E hl7 ![z 2, z 9, psiV m (z 4)] (Or.inl rfl) (z 5)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
    rw [hpt, hev] at e
    have hprod_ne : (∏ k : Fin 8, eval z (U1 k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hUz k
    have hsh_ne : (z 5 - z 9) * (eval ![z 2, z 9, psiV m (z 4)] E.eD *
        eval ![z 2, z 9, psiV m (z 4)] (E.lam 1)) ≠ 0 := by
      have hc := hC1_z
      rw [eval_clear3 (E.eD * E.lam 1) 2 9 4 m z0 (by simpa [g4] using hg4_z)] at hc
      have h29 : eval ![z 2, z 9, psiV m (z 4)] (E.eD * E.lam 1) ≠ 0 := by
        simpa [z] using right_ne_zero_of_mul hc
      rw [map_mul] at h29
      exact mul_ne_zero (by simpa [z] using sub_ne_zero.mpr h59) h29
    exact mul_ne_zero hprod_ne hsh_ne e
  set G : MvPolynomial (Fin 11) K :=
    D0 * D2 * D3 * N0 * N1 * (X 7 - X 9) * g4 * (C (m 0) + C (m 1) * X 7) * (C (m 0) + C (m 1) * X 9)
  have hG_ne : G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hD0_ne hD2_ne) hD3_ne) hN0_ne) hN1_ne) (X11_sub_ne_zero' (by decide)))
      (gam11_ne_zero' hm 4)) (gam11_ne_zero' hm 7)) (gam11_ne_zero' hm 9)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero hG_ne
  simp only [G, g4, map_mul, map_sub, map_add, eval_C, eval_X, ne_eq, mul_eq_zero, not_or] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hD0z, hD2z⟩, hD3z⟩, hN0z⟩, hN1z⟩, h79⟩, hg4z⟩, hg7z⟩, hg9z⟩ := hz
  set y : Fin 11 → K := ![z 0, z 1, z 2, z 4, z 4, z 5, z 7, z 7, z 9, z 9, z 10]
  have hlf0 : update ((initialOfCoords y).lowerFace 0) 7 0 = fun j ↦ eval z (F0 j) := by
    funext j; fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₁₂₃, face, initialOfCoords, y, F0, update]
  have hlf1 : update ((initialOfCoords y).lowerFace 1) 7 0 = fun j ↦ eval z (F0 j) := by
    funext j; fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₁₂₄, face, initialOfCoords, y, F0, update]
  have hlf2 : update ((initialOfCoords y).lowerFace 2) 7 0 = fun j ↦ eval z (F2 j) := by
    funext j; fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₁₃₄, face, initialOfCoords, y, F2, update]
  have hlf3 : update ((initialOfCoords y).lowerFace 3) 7 0 = fun j ↦ eval z (F3 j) := by
    funext j; fin_cases j <;> simp [Initial.lowerFace, Initial.faceLower₂₃₄, face, initialOfCoords, y, F3, update]
  have hl_ne : ∀ ℓ, slope (evalP R) ((initialOfCoords y).lowerFace ℓ) ≠ 0 := fun ℓ ↦ by
    rw [slope_evalP_eq hR]
    match ℓ with
    | 0 => rw [hlf0, ← eval_aeval_eq]; exact hD0z
    | 1 => rw [hlf1, ← eval_aeval_eq]; exact hD0z
    | 2 => rw [hlf2, ← eval_aeval_eq]; exact hD2z
    | 3 => rw [hlf3, ← eval_aeval_eq]; exact hD3z
  have hy2 : (initialOfCoords y).x₁₃₄ (evalP R) = psiV m (z 4) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inr rfl) (hl_ne 2)
      (by simpa [Initial.faceLower₁₃₄, face, initialOfCoords, y] using hg4z)
  have hy3 : (initialOfCoords y).x₂₃₄ (evalP R) = psiV m (z 4) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inr rfl) (hl_ne 3)
      (by simpa [Initial.faceLower₂₃₄, face, initialOfCoords, y] using hg4z)
  have hy0 : (initialOfCoords y).x₁₂₃ (evalP R) = -eval z B0 / eval z D0 := by
    change solve (evalP R) ((initialOfCoords y).lowerFace 0) = _
    rw [solve_evalP_eq hR, hlf0, ← eval_aeval_eq, ← eval_aeval_eq]
  have hy1 : (initialOfCoords y).x₁₂₄ (evalP R) = -eval z B0 / eval z D0 := by
    change solve (evalP R) ((initialOfCoords y).lowerFace 1) = _
    rw [solve_evalP_eq hR, hlf1, ← eval_aeval_eq, ← eval_aeval_eq]
  have hu0_eq : update ((initialOfCoords y).upperFace (evalP R) 0) 7 0 =
      fun k ↦ eval z (L0 k) / eval z (U0 k) := by
    simp only [Initial.upperFace, Initial.faceUpper₁, hy0, hy1, hy2]
    funext k; fin_cases k <;> simp [face, initialOfCoords, y, L0, U0, g4, n4, psiV, update]
  have hu1_eq : update ((initialOfCoords y).upperFace (evalP R) 1) 7 0 =
      fun k ↦ eval z (L1 k) / eval z (U1 k) := by
    simp only [Initial.upperFace, Initial.faceUpper₂, hy0, hy1, hy3]
    funext k; fin_cases k <;> simp [face, initialOfCoords, y, L1, U1, g4, n4, psiV, update]
  have hu0_ne : slope (evalP R) ((initialOfCoords y).upperFace (evalP R) 0) ≠ 0 := by
    rw [slope_evalP_eq hR, hu0_eq]
    intro h0
    have hUz : ∀ k, eval z (U0 k) ≠ 0 := fun k ↦ by fin_cases k <;> simp [U0, g4, hg4z, hD0z]
    have e := eval_clearU (polyMA_pderiv7 hR) L0 U0 z hUz
    rw [h0, mul_zero] at e; exact hN0z e
  have hu1_ne : slope (evalP R) ((initialOfCoords y).upperFace (evalP R) 1) ≠ 0 := by
    rw [slope_evalP_eq hR, hu1_eq]
    intro h0
    have hUz : ∀ k, eval z (U1 k) ≠ 0 := fun k ↦ by fin_cases k <;> simp [U1, g4, hg4z, hD0z]
    have e := eval_clearU (polyMA_pderiv7 hR) L1 U1 z hUz
    rw [h0, mul_zero] at e; exact hN1z e
  exact false_of_two_upper hR hga hm hW (by decide) (by decide) (by decide) y 0 1
    hl_ne hu0_ne hu1_ne (Or.inr rfl) (Or.inr rfl) hg7z hg9z (sub_ne_zero.mp h79)

end CloseV

/-- **O2F-86k. Proposition 65.9**: Möbius exit with `g′ ≢ 0` has empty case (L). -/
theorem prop65_9 [CharZero K] : Prop65_9 (K := K) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro R E m hS hm hG hL
  obtain ⟨a₀, ha₀⟩ := exists_eval_ne_zero hS.eD
  have hl7 : E.lam 7 = 0 := lam_eq_zero_of E a₀ ha₀ (lgrad_seven hS.ord.1)
  rcases singleSupp_of_notGZero hS hm hG hL with ⟨hSS, hl2, hl3⟩ | ⟨hSS, hl1, hl3⟩ | ⟨hSS, hl1, hl2⟩
  · obtain ⟨w, -, hW⟩ := wFormV R E m 1 hS hm (by decide) hSS
    have hoth : oth (1 : Fin 8) = (2, 3) := by decide
    rw [hoth] at hW
    exact close_v1 hS.ma hS.ga E hS.eD hl7 hl2 hl3 hm hW
  · obtain ⟨w, -, hW⟩ := wFormV R E m 2 hS hm (by decide) hSS
    have hoth : oth (2 : Fin 8) = (1, 3) := by decide
    rw [hoth] at hW
    exact close_v2 hS.ma hS.ga E hS.eD hl7 hl1 hl3 hm hW
  · obtain ⟨w, -, hW⟩ := wFormV R E m 3 hS hm (by decide) hSS
    have hoth : oth (3 : Fin 8) = (1, 2) := by decide
    rw [hoth] at hW
    exact close_v3 hS.ma hS.ga E hS.eD hl7 hl1 hl2 hm hW

end

end IntegrableSystems.CubeType.O2ConjS1
