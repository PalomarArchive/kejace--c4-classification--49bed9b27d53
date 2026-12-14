module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lemma651Main
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lemma651
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Zup

/-!
# S1.8: Lemma 65.1 (2), the factorisation `λ_v = N(a₀, a₂)·w_v` (O2F-83c)

Ticket `docs/formalization/o2-conjS-S18-tickets.md` §2 (83c). Jet tower
`docs/conjectures/o2-jet-tower.md` Lemma 65.1 (2).

* `degreeOf_rename_levelMap_le`: the degree of a level polynomial in `a_j` is at most the sum of the
  degrees in the variables of the fibre.
* `lgrad_degreeOf_one_le`: `H_j` mirror, `G_j` (`j = 1, 2, 3`) is affine in `a₁`.
* **`lemma65_1b`**: `Lemma65_1b`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal

noncomputable section

variable {K : Type*} [Field K] [CharZero K] {R : MvPolynomial (Fin 8) K}

private theorem pderiv_comm' {σ : Type*} (i j : σ) (p : MvPolynomial σ K) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_X, h, Pi.single_apply]
    split_ifs <;> simp only [pderiv_one, map_zero, mul_zero, add_zero, mul_one] <;> ring

private theorem pderiv_pderiv_self_of_aff {σ : Type*} [DecidableEq σ] {v : σ}
    {F : MvPolynomial σ K} (h : Aff v F) : pderiv v (pderiv v F) = 0 :=
  pderiv_eq_zero_of_notMem_vars h.eq.2

/-- `∂_{a₂}` of a level polynomial. -/
private theorem pderiv_one_levelMap (F : MvPolynomial (Fin 8) K) :
    pderiv (1 : Fin 4) (rename levelMap F) =
      rename levelMap (pderiv 1 F + pderiv 2 F + pderiv 3 F) := by
  rw [pderiv_rename_sum, Fin.sum_univ_eight]
  simp [levelMap, map_add]

/-- **`H_j` is affine in `a₁`** for a multiaffine rule of type (α) (`j = 1, 2, 3`; the
`R₁ ⊗ D₂` structure of Theorem 13): `∂²_{a₂} H_j = 1·L(∂₄∂₅∂₆R) = 0`, because
`∂³_{a₂}(R|_{Λ̃}) = 3·L(∂₄∂₅∂₆R) = 0`. -/
theorem lgrad_degreeOf_one_le {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (j : Fin 8) (hj : j ∈ ({1, 2, 3} : Finset (Fin 8))) :
    degreeOf 1 (lgrad R j) ≤ 1 := by
  have hA : ∀ v, Aff v R := fun v ↦ aff_of_degreeOf_le (hR v)
  have z1 : ∀ v, pderiv v (pderiv v R) = 0 := fun v ↦ pderiv_pderiv_self_of_aff (hA v)
  have z2 : ∀ v w, pderiv v (pderiv v (pderiv w R)) = 0 := fun v w ↦
    pderiv_pderiv_self_of_aff (aff_pderiv w (hA v))
  set T := pderiv 1 (pderiv 2 (pderiv 3 R)) with hT
  have t444 : pderiv 1 (pderiv 1 (pderiv 1 R)) = 0 := z2 1 1
  have t445 : pderiv 1 (pderiv 1 (pderiv 2 R)) = 0 := z2 1 2
  have t446 : pderiv 1 (pderiv 1 (pderiv 3 R)) = 0 := z2 1 3
  have t454 : pderiv 1 (pderiv 2 (pderiv 1 R)) = 0 := by rw [pderiv_comm' 2 1, z2 1 2]
  have t455 : pderiv 1 (pderiv 2 (pderiv 2 R)) = 0 := by rw [z1 2, map_zero]
  have t456 : pderiv 1 (pderiv 2 (pderiv 3 R)) = T := rfl
  have t464 : pderiv 1 (pderiv 3 (pderiv 1 R)) = 0 := by rw [pderiv_comm' 3 1, z2 1 3]
  have t465 : pderiv 1 (pderiv 3 (pderiv 2 R)) = T := by rw [pderiv_comm' 3 2]
  have t466 : pderiv 1 (pderiv 3 (pderiv 3 R)) = 0 := by rw [z1 3, map_zero]
  have t544 : pderiv 2 (pderiv 1 (pderiv 1 R)) = 0 := by rw [z1 1, map_zero]
  have t545 : pderiv 2 (pderiv 1 (pderiv 2 R)) = 0 := by rw [pderiv_comm' 1 2, z2 2 1]
  have t546 : pderiv 2 (pderiv 1 (pderiv 3 R)) = T := by rw [pderiv_comm' 2 1]
  have t554 : pderiv 2 (pderiv 2 (pderiv 1 R)) = 0 := z2 2 1
  have t555 : pderiv 2 (pderiv 2 (pderiv 2 R)) = 0 := z2 2 2
  have t556 : pderiv 2 (pderiv 2 (pderiv 3 R)) = 0 := z2 2 3
  have t564 : pderiv 2 (pderiv 3 (pderiv 1 R)) = T := by rw [pderiv_comm' 3 1, pderiv_comm' 2 1]
  have t565 : pderiv 2 (pderiv 3 (pderiv 2 R)) = 0 := by rw [pderiv_comm' 3 2, z2 2 3]
  have t566 : pderiv 2 (pderiv 3 (pderiv 3 R)) = 0 := by rw [z1 3, map_zero]
  have t644 : pderiv 3 (pderiv 1 (pderiv 1 R)) = 0 := by rw [z1 1, map_zero]
  have t645 : pderiv 3 (pderiv 1 (pderiv 2 R)) = T := by rw [pderiv_comm' 3 1, pderiv_comm' 3 2]
  have t646 : pderiv 3 (pderiv 1 (pderiv 3 R)) = 0 := by rw [pderiv_comm' 1 3, z2 3 1]
  have t654 : pderiv 3 (pderiv 2 (pderiv 1 R)) = T := by rw [pderiv_comm' 3 2, pderiv_comm' 3 1, pderiv_comm' 2 1]
  have t655 : pderiv 3 (pderiv 2 (pderiv 2 R)) = 0 := by rw [z1 2, map_zero]
  have t656 : pderiv 3 (pderiv 2 (pderiv 3 R)) = 0 := by rw [pderiv_comm' 2 3, z2 3 2]
  have t664 : pderiv 3 (pderiv 3 (pderiv 1 R)) = 0 := z2 3 1
  have t665 : pderiv 3 (pderiv 3 (pderiv 2 R)) = 0 := z2 3 2
  have t666 : pderiv 3 (pderiv 3 (pderiv 3 R)) = 0 := z2 3 3
  have h3 : (6 : MvPolynomial (Fin 4) K) * rename levelMap T = 0 := by
    have e : pderiv (1 : Fin 4) (pderiv 1 (pderiv 1 (rename levelMap R))) = 0 := by
      rw [show rename levelMap R = 0 from hα]; simp
    rw [pderiv_one_levelMap, pderiv_one_levelMap, pderiv_one_levelMap] at e
    simp only [map_add, t444, t445, t446, t454, t455, t456, t464, t465, t466, t544, t545, t546, t554, t555, t556, t564, t565, t566, t644, t645, t646, t654, t655, t656, t664, t665, t666, add_zero, zero_add] at e
    linear_combination e
  have hT0 : rename levelMap T = 0 := by
    have h6 : (6 : MvPolynomial (Fin 4) K) ≠ 0 := by
      rw [show (6 : MvPolynomial (Fin 4) K) = C 6 from rfl]
      exact (C_ne_zero).mpr (by norm_num)
    exact (mul_eq_zero.mp h3).resolve_left h6
  apply degreeOf_le_one_of_pderiv_pderiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl <;>
  · rw [lgrad, pderiv_one_levelMap, pderiv_one_levelMap]
    simp only [map_add, t444, t445, t446, t454, t455, t456, t464, t465, t466, t544, t545, t546, t554, t555, t556, t564, t565, t566, t644, t645, t646, t654, t655, t656, t664, t665, t666, map_zero, add_zero, zero_add, hT0]


/-- Degree in a level variable: at most the sum of the degrees over its fibre. -/
theorem degreeOf_rename_levelMap_le (F : MvPolynomial (Fin 8) K) (j : Fin 4) :
    degreeOf j (rename levelMap F) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin 8 ↦ levelMap i = j), degreeOf i F := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [F.as_sum, map_sum] at hm
  obtain ⟨m0, hm0', hm1⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
  rw [rename_monomial, support_monomial] at hm1
  have hcne : F.coeff m0 ≠ 0 := mem_support_iff.1 hm0'
  rw [if_neg hcne] at hm1
  have hm : m = Finsupp.mapDomain levelMap m0 := Finset.mem_singleton.1 hm1
  subst hm
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finsupp.sum_fintype _ _ (fun i ↦ by simp), ← Finset.sum_filter]
  exact Finset.sum_le_sum fun i _ ↦ monomial_le_degreeOf i hm0'

private theorem degreeOf_pderiv_le'' (i j : Fin 8) (f : MvPolynomial (Fin 8) K) :
    degreeOf i (pderiv j f) ≤ degreeOf i f := by
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hm' : m + Finsupp.single j 1 ∈ f.support := mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have := monomial_le_degreeOf i hm'
  simp only [Finsupp.coe_add, Pi.add_apply] at this
  omega

/-- `lgrad` has degree at most one in `a₀`. -/
theorem lgrad_degreeOf_zero_le {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 8) :
    degreeOf 0 (lgrad R v) ≤ 1 := by
  refine (degreeOf_rename_levelMap_le _ 0).trans ?_
  have : Finset.univ.filter (fun i : Fin 8 ↦ levelMap i = 0) = {0} := by decide
  rw [this, Finset.sum_singleton]
  exact (degreeOf_pderiv_le'' 0 v R).trans (hR 0)

/-- `G_j` (`j ≤ 3`) has degree at most three in `a₂`. -/
theorem lgrad_degreeOf_two_le_three {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 8) :
    degreeOf 2 (lgrad R v) ≤ 3 := by
  refine (degreeOf_rename_levelMap_le _ 2).trans ?_
  have : Finset.univ.filter (fun i : Fin 8 ↦ levelMap i = 2) = {4, 5, 6} := by decide
  rw [this]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h4 := (degreeOf_pderiv_le'' 4 v R).trans (hR 4)
  have h5 := (degreeOf_pderiv_le'' 5 v R).trans (hR 5)
  have h6 := (degreeOf_pderiv_le'' 6 v R).trans (hR 6)
  omega

/-- `H_j` (`j ≥ 4`) has degree at most three in `a₁`. -/
theorem lgrad_degreeOf_one_le_three {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 8) :
    degreeOf 1 (lgrad R v) ≤ 3 := by
  refine (degreeOf_rename_levelMap_le _ 1).trans ?_
  have : Finset.univ.filter (fun i : Fin 8 ↦ levelMap i = 1) = {1, 2, 3} := by decide
  rw [this]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h4 := (degreeOf_pderiv_le'' 1 v R).trans (hR 1)
  have h5 := (degreeOf_pderiv_le'' 2 v R).trans (hR 2)
  have h6 := (degreeOf_pderiv_le'' 3 v R).trans (hR 3)
  omega


local notation "R3" => MvPolynomial (Fin 3) K

private theorem two_ne_zero_of_or {σ : Type*} [DecidableEq σ] {a b : K} (h : a ≠ 0 ∨ b ≠ 0)
    (i : σ) : (C a * X i + C b : MvPolynomial σ K) ≠ 0 := by
  intro h0
  have e1 := congrArg (eval fun _ ↦ (0 : K)) h0
  have e2 := congrArg (eval fun j ↦ if j = i then (1 : K) else 0) h0
  simp at e1 e2
  rcases h with h | h
  · exact h (by rw [e1] at e2; simpa using e2)
  · exact h e1

private theorem mHat_eq {E : ExitData R} {m : Fin 4 → K} {c : K}
    (hD : E.eD = C c * (C (m 0) + C (m 1) * X 1)) (hN : E.eN = C c * (C (m 2) + C (m 3) * X 1)) :
    mHat E.eN E.eD = C c * nPoly m := by
  rw [mHat, hD, hN, nPoly]
  simp only [map_mul, map_add, rename_C, rename_X]
  have : cyc3 1 = 0 := rfl
  rw [this]
  ring

private theorem pos_degreeOf_of_pderiv {σ : Type*} (i : σ) {f : MvPolynomial σ K}
    (h : pderiv i f ≠ 0) : 0 < degreeOf i f :=
  lt_of_le_of_lt (Nat.zero_le _) (degreeOf_pderiv_lt i h)

private theorem lin_explicit {E : ExitData R} {m : Fin 4 → K} {c : K}
    (hD : E.eD = C c * (C (m 0) + C (m 1) * X 1)) (hN : E.eN = C c * (C (m 2) + C (m 3) * X 1)) :
    E.lin = C c * (X 3 * (C (m 0) + C (m 1) * X 1) + (C (m 2) + C (m 3) * X 1)) := by
  rw [ExitData.lin, hD, hN]
  simp only [map_mul, map_add, rename_C, rename_X]
  have : Fin.castSucc (1 : Fin 3) = 1 := rfl
  rw [this]
  ring

/-- **O2F-83c. Lemma 65.1 (2).** -/
theorem lemma65_1b : Lemma65_1b (K := K) := by
  classical
  intro R E m hS
  obtain ⟨hm, c, hc, hD, hN⟩ := hS.psi
  have hR := hS.ma
  have hα : TypeAlpha R := hS.ord.1
  -- divisibility
  have hdiv : ∀ v, ∃ s : R3, v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) → E.lam v = nPoly m * s := by
    intro v
    by_cases hv : v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8))
    · have hdvd : mHat E.eN E.eD ∣ E.lam v := by
        refine mHat_dvd E.cop hS.eD _ ?_
        have := hS.zup v hv
        simpa [ExitData.ZUp, ExitData.upPt, ExitData.exit] using this
      obtain ⟨S, hS'⟩ := hdvd
      refine ⟨C c * S, fun _ ↦ ?_⟩
      rw [hS', mHat_eq hD hN]; ring
    · exact ⟨0, fun h ↦ absurd h hv⟩
  choose w hw using hdiv
  have hlin : E.lin ≠ 0 := by
    intro h
    have := congrArg (pderiv (3 : Fin 4)) h
    rw [ExitData.lin, map_add, Derivation.leibniz, pderiv_X_self, pderiv_last_rename,
      pderiv_last_rename, map_zero] at this
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at this
    exact hS.eD (rename_injective _ (Fin.castSucc_injective 3) (by rw [this, map_zero]))
  have hNne : nPoly m ≠ 0 := by
    intro h
    have := congrArg (pderiv (2 : Fin 3)) h
    have e : pderiv (2 : Fin 3) (nPoly m) = C (m 1) * X 0 + C (m 0) := by
      simp [nPoly, pderiv_X]; ring
    rw [e, map_zero] at this
    exact two_ne_zero_of_or (a := m 1) (b := m 0) (hm.symm) 0 this
  have hN2 : 1 ≤ degreeOf (2 : Fin 3) (nPoly m) := by
    have e : pderiv (2 : Fin 3) (nPoly m) = C (m 1) * X 0 + C (m 0) := by
      simp [nPoly, pderiv_X]; ring
    exact pos_degreeOf_of_pderiv 2 (by rw [e]; exact two_ne_zero_of_or hm.symm 0)
  have key : ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), ∀ i : Fin 3, w v ≠ 0 →
      degreeOf (Fin.castSucc i) (lgrad R v) =
        degreeOf (Fin.castSucc i) E.lin + degreeOf i (nPoly m) + degreeOf i (w v) := by
    intro v hv i hwv
    have hg : lgrad R v = E.lin * (rename Fin.castSucc (nPoly m) * rename Fin.castSucc (w v)) := by
      rw [E.grad v, hw v hv, map_mul]; rfl
    have hr : ∀ p : R3, p ≠ 0 → rename Fin.castSucc p ≠ 0 := fun p hp h ↦
      hp (rename_injective _ (Fin.castSucc_injective 3) (by rw [h, map_zero]))
    have hren : ∀ p : R3, degreeOf (Fin.castSucc i) (rename Fin.castSucc p) = degreeOf i p :=
      fun p ↦ degreeOf_rename_of_injective (Fin.castSucc_injective 3) i
    rw [hg, degreeOf_mul_eq hlin (mul_ne_zero (hr _ hNne) (hr _ hwv)),
      degreeOf_mul_eq (hr _ hNne) (hr _ hwv), hren, hren]
    ring
  have hZ : ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), v ∈ ({1, 2, 3} : Finset (Fin 8)) ∨
      v ∈ ({4, 5, 6} : Finset (Fin 8)) := fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; omega
  have vsub : ∀ (q : R3) (S : Finset (Fin 3)), (∀ i, i ∉ S → degreeOf i q = 0) → q.vars ⊆ S :=
    fun q S h i hi ↦ by
      by_contra hne
      exact (mem_vars_iff_degreeOf_ne_zero.1 hi) (h i hne)
  refine ⟨w, fun v hv ↦ hw v hv, ?_, ?_⟩
  · intro hmob
    have hm13 : m 1 ≠ 0 ∨ m 3 ≠ 0 := by
      by_contra h
      push Not at h
      exact hmob (by simp [mobDet, h.1, h.2])
    have hN0 : 1 ≤ degreeOf (0 : Fin 3) (nPoly m) := by
      have e : pderiv (0 : Fin 3) (nPoly m) = C (m 1) * X 2 + C (m 3) := by
        simp [nPoly, pderiv_X]; ring
      exact pos_degreeOf_of_pderiv 0 (by rw [e]; exact two_ne_zero_of_or hm13 2)
    have hL1 : 1 ≤ degreeOf (1 : Fin 4) E.lin := by
      have e : pderiv (1 : Fin 4) E.lin = C c * (C (m 1) * X 3 + C (m 3)) := by
        rw [lin_explicit hD hN]; simp [pderiv_X, mul_comm]
      exact pos_degreeOf_of_pderiv 1 (by
        rw [e]; exact mul_ne_zero (C_ne_zero.2 hc) (two_ne_zero_of_or hm13 3))
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · have hv' : v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; omega
      by_cases hw0 : w v = 0
      · simp [hw0]
      have k0 : degreeOf (0 : Fin 4) (lgrad R v) = degreeOf (0 : Fin 4) E.lin +
          degreeOf (0 : Fin 3) (nPoly m) + degreeOf (0 : Fin 3) (w v) := key v hv' 0 hw0
      have k1 : degreeOf (1 : Fin 4) (lgrad R v) = degreeOf (1 : Fin 4) E.lin +
          degreeOf (1 : Fin 3) (nPoly m) + degreeOf (1 : Fin 3) (w v) := key v hv' 1 hw0
      have k2 : degreeOf (2 : Fin 4) (lgrad R v) = degreeOf (2 : Fin 4) E.lin +
          degreeOf (2 : Fin 3) (nPoly m) + degreeOf (2 : Fin 3) (w v) := key v hv' 2 hw0
      have b0 := lgrad_degreeOf_zero_le hR v
      have b1 := lgrad_degreeOf_one_le hR hα v hv
      have b2 := lgrad_degreeOf_two_le_three hR v
      refine ⟨vsub _ _ fun i hi ↦ ?_, by omega⟩
      have : i = 0 ∨ i = 1 := by
        revert i; decide
      rcases this with rfl | rfl <;> omega
    · have hv' : v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; omega
      by_cases hw0 : w v = 0
      · simp [hw0]
      have k0 : degreeOf (0 : Fin 4) (lgrad R v) = degreeOf (0 : Fin 4) E.lin +
          degreeOf (0 : Fin 3) (nPoly m) + degreeOf (0 : Fin 3) (w v) := key v hv' 0 hw0
      have k1 : degreeOf (1 : Fin 4) (lgrad R v) = degreeOf (1 : Fin 4) E.lin +
          degreeOf (1 : Fin 3) (nPoly m) + degreeOf (1 : Fin 3) (w v) := key v hv' 1 hw0
      have k2 : degreeOf (2 : Fin 4) (lgrad R v) = degreeOf (2 : Fin 4) E.lin +
          degreeOf (2 : Fin 3) (nPoly m) + degreeOf (2 : Fin 3) (w v) := key v hv' 2 hw0
      have b0 := lgrad_degreeOf_zero_le hR v
      have b1 := lgrad_degreeOf_one_le_three hR v
      have b2 := lgrad_degreeOf_two_le hR hα v hv
      refine ⟨vsub _ _ fun i hi ↦ ?_, by omega⟩
      have : i = 0 ∨ i = 2 := by
        revert i; decide
      rcases this with rfl | rfl <;> omega
  · intro hmob v hv
    have hv' : v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; omega
    by_cases hw0 : w v = 0
    · simp [hw0]
    have k2 : degreeOf (2 : Fin 4) (lgrad R v) = degreeOf (2 : Fin 4) E.lin +
        degreeOf (2 : Fin 3) (nPoly m) + degreeOf (2 : Fin 3) (w v) := key v hv' 2 hw0
    have b2 := lgrad_degreeOf_two_le hR hα v hv
    refine vsub _ _ fun i hi ↦ ?_
    have : i = 2 := by
      revert i; decide
    subst this
    omega

end

end IntegrableSystems.CubeType.O2ConjS1
