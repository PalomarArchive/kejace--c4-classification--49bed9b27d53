module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Exit
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Zup
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Basic

/-!
# S1.8: Lemma 59.1 (1), the exit does not depend on `a₀` (first step of O2F-83b)

Ticket `docs/formalization/o2-conjS-S18-tickets.md` §2 (83b, `Lemma65_1a`). Jet tower
`docs/conjectures/o2-jet-tower.md` Lemma 59.1 (1): "if `∂₀e ≢ 0`, the point `a′` is generic and
`λ ≡ 0`".

* **`exitWr_eq_zero_of_zup`**: with `eD ≠ 0`, `¬ SubC R` and `λ_v(a′) = 0` for `v = 4, 5`, the
  Wronskian `∂₀eN·eD − eN·∂₀eD` vanishes (`∂₀e ≡ 0`). Proof: otherwise `a′` is generic
  (`ExitData.eq_zero_of_aeval_upPt`, O2F-76), so `λ₄ = λ₅ = 0` and `R` is in sub-case (C).

* `degreeOf_pderiv_lt`, `pderiv_eq_zero_of_dvd_pderiv`; **`pderiv_zero_eN_eD_of_zup`**: `eN`, `eD`
  are free of `a₀` (coprimality).

Not claimed: the rest of `Lemma65_1a` (`e` free of `a₂`, `ψ` Möbius or constant).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- **Lemma 59.1 (1)**: the exit does not depend on `a₀` (`∂₀e ≡ 0`, cleared). -/
theorem exitWr_eq_zero_of_zup {R : MvPolynomial (Fin 8) K} (E : ExitData R) (hD : E.eD ≠ 0)
    (hC : ¬ SubC R) (h4 : E.ZUp 4) (h5 : E.ZUp 5) :
    pderiv 0 E.eN * E.eD - E.eN * pderiv 0 E.eD = 0 := by
  by_contra hW
  have l4 := E.eq_zero_of_aeval_upPt hD hW h4
  have l5 := E.eq_zero_of_aeval_upPt hD hW h5
  exact hC ⟨by rw [E.grad, l4, map_zero, mul_zero], by rw [E.grad, l5, map_zero, mul_zero]⟩

omit [CharZero K] in
/-- **The degree drops under differentiation**: if `∂ᵢf ≠ 0`, then
`degreeOf i (∂ᵢf) < degreeOf i f`. -/
theorem degreeOf_pderiv_lt {σ : Type*} (i : σ) {f : MvPolynomial σ K} (h : pderiv i f ≠ 0) :
    degreeOf i (pderiv i f) < degreeOf i f := by
  classical
  have key : ∀ m ∈ (pderiv i f).support, m i + 1 ≤ degreeOf i f := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single i 1 ∈ f.support :=
      mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have := monomial_le_degreeOf i hm'
    simpa using this
  obtain ⟨m, hm⟩ := (MvPolynomial.support_nonempty).mpr h
  have hd : 0 < degreeOf i f := by have := key m hm; omega
  rw [degreeOf_lt_iff hd]
  intro m' hm'
  have := key m' hm'
  omega

omit [CharZero K] in
/-- A polynomial that divides its own partial derivative has zero partial derivative. -/
theorem pderiv_eq_zero_of_dvd_pderiv {σ : Type*} (i : σ) {f : MvPolynomial σ K}
    (h : f ∣ pderiv i f) : pderiv i f = 0 := by
  by_contra hne
  obtain ⟨g, hg⟩ := h
  have hf : f ≠ 0 := by rintro rfl; exact hne (by simp)
  have hg0 : g ≠ 0 := by rintro rfl; exact hne (by rw [hg, mul_zero])
  have h1 := degreeOf_pderiv_lt i hne
  rw [hg, degreeOf_mul_eq hf hg0] at h1
  omega

/-- **Lemma 59.1 (1), strong form**: the numerator and denominator of the exit do not contain
`a₀` (`e ∈ K(a₁, a₂)`). -/
theorem pderiv_zero_eN_eD_of_zup {R : MvPolynomial (Fin 8) K} (E : ExitData R) (hD : E.eD ≠ 0)
    (hC : ¬ SubC R) (h4 : E.ZUp 4) (h5 : E.ZUp 5) :
    pderiv 0 E.eN = 0 ∧ pderiv 0 E.eD = 0 := by
  have hW := exitWr_eq_zero_of_zup E hD hC h4 h5
  have hdvd : E.eD ∣ E.eN * pderiv 0 E.eD :=
    ⟨pderiv 0 E.eN, by rw [mul_comm E.eD]; exact (sub_eq_zero.mp hW).symm⟩
  have hDD : pderiv 0 E.eD = 0 :=
    pderiv_eq_zero_of_dvd_pderiv 0 (E.cop.symm.dvd_of_dvd_mul_left hdvd)
  refine ⟨?_, hDD⟩
  rw [hDD, mul_zero, sub_zero] at hW
  exact (mul_eq_zero.mp hW).resolve_right hD

/-! ## `H_j` is affine in `a₂` -/

omit [CharZero K] in
private theorem pderiv_comm' {σ : Type*} (i j : σ) (p : MvPolynomial σ K) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_X, h, Pi.single_apply]
    split_ifs <;> simp only [pderiv_one, map_zero, mul_zero, add_zero, mul_one] <;> ring

/-- In characteristic zero, `∂ᵢ∂ᵢf = 0` gives `degreeOf i f ≤ 1`. -/
theorem degreeOf_le_one_of_pderiv_pderiv {σ : Type*} (i : σ) {f : MvPolynomial σ K}
    (h : pderiv i (pderiv i f) = 0) : degreeOf i f ≤ 1 := by
  classical
  by_contra hc
  push Not at hc
  have hlt : ¬ degreeOf i f < 2 := by omega
  rw [degreeOf_lt_iff (by norm_num)] at hlt
  push Not at hlt
  obtain ⟨m, hm, hmi⟩ := hlt
  set m' : σ →₀ ℕ := m - Finsupp.single i 2
  have hm' : m' + Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext k
    simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    split_ifs with hk
    · subst hk; omega
    · omega
  have hc0 := congrArg (fun q ↦ q.coeff m') h
  have coeff_zero' : (0 : MvPolynomial σ K).coeff m' = 0 := rfl
  simp only [coeff_pderiv, coeff_zero'] at hc0
  rw [hm'] at hc0
  rw [mem_support_iff] at hm
  exact (mul_ne_zero (mul_ne_zero hm (Nat.cast_add_one_ne_zero _))
    (Nat.cast_add_one_ne_zero _)) hc0

omit [CharZero K] in
private theorem pderiv_pderiv_self_of_aff {σ : Type*} [DecidableEq σ] {v : σ}
    {F : MvPolynomial σ K} (h : Aff v F) : pderiv v (pderiv v F) = 0 :=
  pderiv_eq_zero_of_notMem_vars h.eq.2

omit [CharZero K] in
/-- `∂_{a₂}` of a level polynomial. -/
private theorem pderiv_two_levelMap (F : MvPolynomial (Fin 8) K) :
    pderiv (2 : Fin 4) (rename levelMap F) =
      rename levelMap (pderiv 4 F + pderiv 5 F + pderiv 6 F) := by
  rw [pderiv_rename_sum, Fin.sum_univ_eight]
  simp [levelMap, map_add]

/-- **`H_j` is affine in `a₂`** for a multiaffine rule of type (α) (`j = 4, 5, 6`; the
`R₁ ⊗ D₂` structure of Theorem 13): `∂²_{a₂} H_j = 2·L(∂₄∂₅∂₆R) = 0`, because
`∂³_{a₂}(R|_{Λ̃}) = 6·L(∂₄∂₅∂₆R) = 0`. -/
theorem lgrad_degreeOf_two_le {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (j : Fin 8) (hj : j ∈ ({4, 5, 6} : Finset (Fin 8))) :
    degreeOf 2 (lgrad R j) ≤ 1 := by
  have hA : ∀ v, Aff v R := fun v ↦ aff_of_degreeOf_le (hR v)
  have z1 : ∀ v, pderiv v (pderiv v R) = 0 := fun v ↦ pderiv_pderiv_self_of_aff (hA v)
  have z2 : ∀ v w, pderiv v (pderiv v (pderiv w R)) = 0 := fun v w ↦
    pderiv_pderiv_self_of_aff (aff_pderiv w (hA v))
  set T := pderiv 4 (pderiv 5 (pderiv 6 R)) with hT
  have t444 : pderiv 4 (pderiv 4 (pderiv 4 R)) = 0 := z2 4 4
  have t445 : pderiv 4 (pderiv 4 (pderiv 5 R)) = 0 := z2 4 5
  have t446 : pderiv 4 (pderiv 4 (pderiv 6 R)) = 0 := z2 4 6
  have t454 : pderiv 4 (pderiv 5 (pderiv 4 R)) = 0 := by rw [pderiv_comm' 5 4, z2 4 5]
  have t455 : pderiv 4 (pderiv 5 (pderiv 5 R)) = 0 := by rw [z1 5, map_zero]
  have t456 : pderiv 4 (pderiv 5 (pderiv 6 R)) = T := rfl
  have t464 : pderiv 4 (pderiv 6 (pderiv 4 R)) = 0 := by rw [pderiv_comm' 6 4, z2 4 6]
  have t465 : pderiv 4 (pderiv 6 (pderiv 5 R)) = T := by rw [pderiv_comm' 6 5]
  have t466 : pderiv 4 (pderiv 6 (pderiv 6 R)) = 0 := by rw [z1 6, map_zero]
  have t544 : pderiv 5 (pderiv 4 (pderiv 4 R)) = 0 := by rw [z1 4, map_zero]
  have t545 : pderiv 5 (pderiv 4 (pderiv 5 R)) = 0 := by rw [pderiv_comm' 4 5, z2 5 4]
  have t546 : pderiv 5 (pderiv 4 (pderiv 6 R)) = T := by rw [pderiv_comm' 5 4]
  have t554 : pderiv 5 (pderiv 5 (pderiv 4 R)) = 0 := z2 5 4
  have t555 : pderiv 5 (pderiv 5 (pderiv 5 R)) = 0 := z2 5 5
  have t556 : pderiv 5 (pderiv 5 (pderiv 6 R)) = 0 := z2 5 6
  have t564 : pderiv 5 (pderiv 6 (pderiv 4 R)) = T := by rw [pderiv_comm' 6 4, pderiv_comm' 5 4]
  have t565 : pderiv 5 (pderiv 6 (pderiv 5 R)) = 0 := by rw [pderiv_comm' 6 5, z2 5 6]
  have t566 : pderiv 5 (pderiv 6 (pderiv 6 R)) = 0 := by rw [z1 6, map_zero]
  have t644 : pderiv 6 (pderiv 4 (pderiv 4 R)) = 0 := by rw [z1 4, map_zero]
  have t645 : pderiv 6 (pderiv 4 (pderiv 5 R)) = T := by rw [pderiv_comm' 6 4, pderiv_comm' 6 5]
  have t646 : pderiv 6 (pderiv 4 (pderiv 6 R)) = 0 := by rw [pderiv_comm' 4 6, z2 6 4]
  have t654 : pderiv 6 (pderiv 5 (pderiv 4 R)) = T := by rw [pderiv_comm' 6 5, pderiv_comm' 6 4, pderiv_comm' 5 4]
  have t655 : pderiv 6 (pderiv 5 (pderiv 5 R)) = 0 := by rw [z1 5, map_zero]
  have t656 : pderiv 6 (pderiv 5 (pderiv 6 R)) = 0 := by rw [pderiv_comm' 5 6, z2 6 5]
  have t664 : pderiv 6 (pderiv 6 (pderiv 4 R)) = 0 := z2 6 4
  have t665 : pderiv 6 (pderiv 6 (pderiv 5 R)) = 0 := z2 6 5
  have t666 : pderiv 6 (pderiv 6 (pderiv 6 R)) = 0 := z2 6 6
  have h3 : (6 : MvPolynomial (Fin 4) K) * rename levelMap T = 0 := by
    have e : pderiv (2 : Fin 4) (pderiv 2 (pderiv 2 (rename levelMap R))) = 0 := by
      rw [show rename levelMap R = 0 from hα]; simp
    rw [pderiv_two_levelMap, pderiv_two_levelMap, pderiv_two_levelMap] at e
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
  · rw [lgrad, pderiv_two_levelMap, pderiv_two_levelMap]
    simp only [map_add, t444, t445, t446, t454, t455, t456, t464, t465, t466, t544, t545, t546, t554, t555, t556, t564, t565, t566, t644, t645, t646, t654, t655, t656, t664, t665, t666, map_zero, add_zero, zero_add, hT0]

end

end IntegrableSystems.CubeType.O2ConjS1
