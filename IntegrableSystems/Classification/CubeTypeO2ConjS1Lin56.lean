module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# S1 sub-case (B): linear lower rules, Lemma 56.3 (O2F-80)

Jet tower `docs/conjectures/o2-jet-tower.md` §56. Statement `Lemma56_3` is in
`CubeTypeO2ConjS1Lin` (lane L10).

* `eq_zero_of_jet2`: Lemma 45.1 in jet form, for polynomials of degree `≤ 1` in `X₁, …, X₆` only
  (any degree in `X₀`, `X₇`): if the value, the gradient and the Hessian vanish on the level
  subspace, the polynomial is zero.
* `pderiv_eq_zero_of_wr`: a coprime pair with vanishing Wronskian `∂N·D − N·∂D` is free of the
  variable (characteristic zero).
* `mem_vars_sq_of`, `mem_vars_cube_of_jet`: Taylor expansion at a point modulo the powers of the
  ideal of the variables.
* **`lemma56_3`** (characteristic zero): `Lemma56_3`. The order-3 step uses `eq_zero_of_jet2`
  directly (no `Lemma56_4` needed): `W = γ(X₀)·B − δ(X₀)·A` has degree `≤ 1` in `X₁, …, X₆`.
* **`lemma56_5`** (characteristic zero): `Lemma56_5`, the exit is free of `a₀, a₁` (via
  `ExitData.eq_zero_of_aeval_upPt`, `eq_zero_of_aeval_exit2`, O2F-76).
* Statements only: `Lemma56_5Mob` (Möbius part of 56.5), `Thm63_1`, `Thm56_6` (case `s = 5`;
  `thm56_6_of_thm63_1`).

Not claimed: Lemma 56.2 (not stated), `Lemma56_5Mob`, `Thm56_6`, `Thm63_1`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-! ## Lemma 45.1 in jet form -/

section Jet

private theorem tauB_one_eq_zero' {R : MvPolynomial (Fin 8) K} (h4 : Aff 4 R) (h5 : Aff 5 R)
    (h6 : Aff 6 R) (h0 : tauB 1 2 3 (tauB 4 5 6 R) = 0)
    (h4' : tauB 1 2 3 (tauB 4 5 6 (pderiv 4 R)) = 0)
    (h5' : tauB 1 2 3 (tauB 4 5 6 (pderiv 5 R)) = 0) : tauB 1 2 3 R = 0 := by
  have l4 : Loc (4 : Fin 8) (Function.update (Function.update X 1 (X 3)) 2 (X 3) :
      Fin 8 → MvPolynomial (Fin 8) K) := loc_tauB (by decide) (by decide) (by decide)
  have l5 : Loc (5 : Fin 8) (Function.update (Function.update X 1 (X 3)) 2 (X 3) :
      Fin 8 → MvPolynomial (Fin 8) K) := loc_tauB (by decide) (by decide) (by decide)
  have l6 : Loc (6 : Fin 8) (Function.update (Function.update X 1 (X 3)) 2 (X 3) :
      Fin 8 → MvPolynomial (Fin 8) K) := loc_tauB (by decide) (by decide) (by decide)
  refine block_zero (i := 4) (j := 5) (c := 6) (by decide) (by decide) (by decide)
    (aff_aeval l4 h4) (aff_aeval l5 h5) (aff_aeval l6 h6) ?_ ?_ ?_
  · rw [← tauB_comm]; exact h0
  · rw [pderiv_tauB_comm (by decide) (by decide) (by decide), ← tauB_comm]; exact h4'
  · rw [pderiv_tauB_comm (by decide) (by decide) (by decide), ← tauB_comm]; exact h5'

private theorem tauB_two_eq_zero' {R : MvPolynomial (Fin 8) K} (h1 : Aff 1 R) (h2 : Aff 2 R)
    (h3 : Aff 3 R) (h0 : tauB 1 2 3 (tauB 4 5 6 R) = 0)
    (h1' : tauB 1 2 3 (tauB 4 5 6 (pderiv 1 R)) = 0)
    (h2' : tauB 1 2 3 (tauB 4 5 6 (pderiv 2 R)) = 0) : tauB 4 5 6 R = 0 := by
  have l1 : Loc (1 : Fin 8) (Function.update (Function.update X 4 (X 6)) 5 (X 6) :
      Fin 8 → MvPolynomial (Fin 8) K) := loc_tauB (by decide) (by decide) (by decide)
  have l2 : Loc (2 : Fin 8) (Function.update (Function.update X 4 (X 6)) 5 (X 6) :
      Fin 8 → MvPolynomial (Fin 8) K) := loc_tauB (by decide) (by decide) (by decide)
  have l3 : Loc (3 : Fin 8) (Function.update (Function.update X 4 (X 6)) 5 (X 6) :
      Fin 8 → MvPolynomial (Fin 8) K) := loc_tauB (by decide) (by decide) (by decide)
  refine block_zero (i := 1) (j := 2) (c := 3) (by decide) (by decide) (by decide)
    (aff_aeval l1 h1) (aff_aeval l2 h2) (aff_aeval l3 h3) h0 ?_ ?_
  · rw [pderiv_tauB_comm (by decide) (by decide) (by decide)]; exact h1'
  · rw [pderiv_tauB_comm (by decide) (by decide) (by decide)]; exact h2'

/-- **Lemma 45.1, jet form.** A polynomial of degree `≤ 1` in each of `X₁, …, X₆` whose value,
first and second derivatives all vanish after collapsing both blocks is zero. -/
theorem eq_zero_of_jet2 {R : MvPolynomial (Fin 8) K}
    (hA : ∀ v : Fin 8, v ≠ 0 → v ≠ 7 → Aff v R) (h0 : tauB 1 2 3 (tauB 4 5 6 R) = 0)
    (h1 : ∀ k, tauB 1 2 3 (tauB 4 5 6 (pderiv k R)) = 0)
    (h2 : ∀ k l, tauB 1 2 3 (tauB 4 5 6 (pderiv l (pderiv k R))) = 0) : R = 0 := by
  have A1 := hA 1 (by decide) (by decide)
  have A2 := hA 2 (by decide) (by decide)
  have A3 := hA 3 (by decide) (by decide)
  have A4 := hA 4 (by decide) (by decide)
  have A5 := hA 5 (by decide) (by decide)
  have A6 := hA 6 (by decide) (by decide)
  have t1 := tauB_one_eq_zero' A4 A5 A6 h0 (h1 4) (h1 5)
  have hdec := block_decomp (i := 1) (j := 2) (c := 3) (by decide) (by decide) (by decide)
    A1 A2 A3 t1
  have hk : ∀ k, tauB 1 2 3 (pderiv k R) = 0 := fun k ↦
    tauB_one_eq_zero' (aff_pderiv k A4) (aff_pderiv k A5) (aff_pderiv k A6) (h1 k) (h2 k 4)
      (h2 k 5)
  have a1 : (1 : Fin 8) ∉ (cA 1 2 3 R).vars := cA_i (by decide) A1
  have a3 : (3 : Fin 8) ∉ (cA 1 2 3 R).vars := cA_c (by decide) (by decide) A3
  have a2 := cA_aff_j (c := (3 : Fin 8)) (show (1 : Fin 8) ≠ 2 by decide) A2
  have b2 : (2 : Fin 8) ∉ (cB 1 2 3 R).vars := cB_j (by decide) A2
  have b3 : (3 : Fin 8) ∉ (cB 1 2 3 R).vars := cB_c (by decide) (by decide) A3
  have b1 := cB_aff_i (j := (2 : Fin 8)) (c := (3 : Fin 8)) A1
  have d1 : pderiv 1 R = cA 1 2 3 R + (X 2 - X 3) * pderiv 1 (cB 1 2 3 R) := by
    conv_lhs => rw [hdec]
    simp only [map_add, map_sub, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (show (2 : Fin 8) ≠ 1 by decide),
      pderiv_X_of_ne (show (3 : Fin 8) ≠ 1 by decide), pderiv_eq_zero_of_notMem_vars a1]
    ring
  have d2 : pderiv 2 R = (X 1 - X 3) * pderiv 2 (cA 1 2 3 R) + cB 1 2 3 R := by
    conv_lhs => rw [hdec]
    simp only [map_add, map_sub, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (show (1 : Fin 8) ≠ 2 by decide),
      pderiv_X_of_ne (show (3 : Fin 8) ≠ 2 by decide), pderiv_eq_zero_of_notMem_vars b2]
    ring
  have tA : tauB 1 2 3 (cA 1 2 3 R) = 0 := by
    have := hk 1
    rwa [d1, map_add, map_mul, map_sub, tauB_X_j, tauB_X_c (by decide) (by decide), sub_self,
      zero_mul, add_zero] at this
  have tB : tauB 1 2 3 (cB 1 2 3 R) = 0 := by
    have := hk 2
    rwa [d2, map_add, map_mul, map_sub, tauB_X_i (by decide), tauB_X_c (by decide) (by decide),
      sub_self, zero_mul, zero_add] at this
  have zA : cA 1 2 3 R = 0 :=
    eq_zero_of_tauB_eq_zero (u := 2)
      ⟨notMem_vars_pderiv 2 a1, a2.eq.2, notMem_vars_pderiv 2 a3⟩
      ⟨notMem_vars_zs a1, notMem_vars_zs_self 2 _, notMem_vars_zs a3⟩ tauB_X_j a2.eq.1 tA
  have zB : cB 1 2 3 R = 0 :=
    eq_zero_of_tauB_eq_zero (u := 1)
      ⟨b1.eq.2, notMem_vars_pderiv 1 b2, notMem_vars_pderiv 1 b3⟩
      ⟨notMem_vars_zs_self 1 _, notMem_vars_zs b2, notMem_vars_zs b3⟩ (tauB_X_i (by decide))
      b1.eq.1 tB
  linear_combination hdec + (X 1 - X 3) * zA + (X 2 - X 3) * zB

/-- The collapse of both blocks kills a polynomial whose level restriction is zero. -/
theorem tauB_tauB_eq_zero_of_rename {p : MvPolynomial (Fin 8) K}
    (h : rename levelMap p = 0) : tauB 1 2 3 (tauB 4 5 6 p) = 0 := by
  rw [← rename_levelSec_levelMap, ← rename_rename, h, map_zero]

end Jet

/-! ## Coprime pairs with vanishing Wronskian -/

section Wronskian

variable {σ : Type*}

private theorem degreeOf_pderiv_lt' {p : MvPolynomial σ K} {i : σ} (h : pderiv i p ≠ 0) :
    (pderiv i p).degreeOf i < p.degreeOf i := by
  classical
  have key : ∀ m ∈ (pderiv i p).support, m i + 1 ≤ p.degreeOf i := by
    intro m hm
    have hc : p.coeff (m + Finsupp.single i 1) ≠ 0 :=
      left_ne_zero_of_mul (by simpa only [coeff_pderiv] using mem_support_iff.mp hm)
    have := monomial_le_degreeOf i (mem_support_iff.mpr hc)
    simpa using this
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero h
  have hm' := key m (mem_support_iff.mpr hm)
  have hle : (pderiv i p).degreeOf i ≤ p.degreeOf i - 1 :=
    degreeOf_le_iff.mpr fun m hm ↦ by have := key m hm; omega
  omega

private theorem pderiv_eq_zero_of_dvd {p : MvPolynomial σ K} {i : σ} (h : p ∣ pderiv i p) :
    pderiv i p = 0 := by
  by_contra h0
  have hp : p ≠ 0 := by rintro rfl; exact h0 (by simp)
  obtain ⟨q, hq⟩ := h
  have hq0 : q ≠ 0 := by rintro rfl; exact h0 (by rw [hq, mul_zero])
  have h1 := degreeOf_pderiv_lt' h0
  rw [hq, degreeOf_mul_eq hp hq0] at h1
  omega

/-- A coprime pair with vanishing Wronskian `∂ᵢN·D − N·∂ᵢD` has `∂ᵢN = ∂ᵢD = 0`. -/
theorem pderiv_eq_zero_of_wr {N D : MvPolynomial σ K} (hc : IsRelPrime N D) {i : σ}
    (h : pderiv i N * D - N * pderiv i D = 0) : pderiv i N = 0 ∧ pderiv i D = 0 := by
  refine ⟨pderiv_eq_zero_of_dvd (hc.dvd_of_dvd_mul_right ⟨pderiv i D, by linear_combination h⟩),
    pderiv_eq_zero_of_dvd (hc.symm.dvd_of_dvd_mul_left ⟨pderiv i N, by linear_combination -h⟩)⟩

end Wronskian

/-! ## Small polynomial facts -/

section Facts

variable {σ : Type*}

private theorem degreeOf_eq_zero_of_pderiv' [CharZero K] {g : MvPolynomial σ K} {p : σ}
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

/-- In characteristic zero, `∂ₚg = 0` means that `X_p` does not occur in `g`. -/
theorem notMem_vars_of_pderiv_eq_zero [CharZero K] {g : MvPolynomial σ K} {p : σ}
    (hg : pderiv p g = 0) : p ∉ g.vars := by
  classical
  rw [mem_vars_iff_degreeOf_ne_zero, not_not]
  exact degreeOf_eq_zero_of_pderiv' hg

theorem notMem_vars_mul' [DecidableEq σ] {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars)
    (hq : k ∉ q.vars) : k ∉ (p * q).vars := fun h ↦ by
  rcases Finset.mem_union.mp (vars_mul p q h) with h | h
  · exact hp h
  · exact hq h

theorem aff_mul_free [DecidableEq σ] {k : σ} {a b : MvPolynomial σ K} (ha : k ∉ a.vars)
    (hb : Aff k b) : Aff k (a * b) := by
  obtain ⟨b1, b0, h1, h0, rfl⟩ := hb
  exact ⟨a * b1, a * b0, notMem_vars_mul' ha h1, notMem_vars_mul' ha h0, by ring⟩

/-- A polynomial vanishing off a nonzero polynomial is zero. -/
theorem eq_zero_of_generic {n : ℕ} [Infinite K] {g F : MvPolynomial (Fin n) K} (hg : g ≠ 0)
    (h : ∀ a, eval a g ≠ 0 → eval a F = 0) : F = 0 := by
  have h0 : g * F = 0 := MvPolynomial.funext fun a ↦ by
    rw [map_mul, map_zero]
    by_cases ha : eval a g = 0
    · rw [ha, zero_mul]
    · rw [h a ha, mul_zero]
  exact (mul_eq_zero.mp h0).resolve_left hg

/-- A polynomial in the level variables, free of `y`, that vanishes at `(a, s(a))` for generic
`a` is zero. -/
theorem eq_zero_of_generic_level [Infinite K] {g : MvPolynomial (Fin 3) K}
    {Q : MvPolynomial (Fin 4) K} (hg : g ≠ 0) (h3 : (3 : Fin 4) ∉ Q.vars)
    (s : (Fin 3 → K) → K) (h : ∀ a, eval a g ≠ 0 → eval (zlev a (s a)) Q = 0) : Q = 0 := by
  have h0 : rename Fin.castSucc g * Q = 0 := MvPolynomial.funext fun z ↦ by
    rw [map_mul, map_zero, eval_rename]
    by_cases ha : eval (z ∘ Fin.castSucc) g = 0
    · rw [ha, zero_mul]
    · have hz : z = Function.update (zlev (z ∘ Fin.castSucc) (s (z ∘ Fin.castSucc))) 3 (z 3) := by
        funext i; fin_cases i <;> rfl
      have e : eval z Q = eval (zlev (z ∘ Fin.castSucc) (s (z ∘ Fin.castSucc))) Q := by
        conv_lhs => rw [hz]
        exact O2ConjSInfra.eval_update_of_notMem_vars h3 _ _
      rw [e, h _ ha, mul_zero]
  have hg' : rename Fin.castSucc g ≠ 0 := fun h0 ↦
    hg (rename_injective _ (Fin.castSucc_injective 3) (by rw [h0, map_zero]))
  exact (mul_eq_zero.mp h0).resolve_left hg'

end Facts

/-! ## Taylor expansion modulo powers of the ideal of the variables -/

section Taylor

local notation "M8" => idealOfVars (Fin 8) K

theorem mem_vars_of_eval_zero {f : MvPolynomial (Fin 8) K} (h : eval 0 f = 0) : f ∈ M8 := by
  rw [← pow_one M8, mem_pow_idealOfVars_iff']
  intro x hx
  have : x = 0 := (Finsupp.degree_eq_zero_iff x).mp (by omega)
  rw [this, ← eval_zero_eq_coeff, h]

theorem eval_zero_of_mem_vars {f : MvPolynomial (Fin 8) K} (h : f ∈ M8) : eval 0 f = 0 := by
  rw [← pow_one M8, mem_pow_idealOfVars_iff'] at h
  rw [eval_zero_eq_coeff]
  exact h 0 (by simp)

private theorem degree_eq_one' {x : Fin 8 →₀ ℕ} (h : x.degree = 1) :
    ∃ u, x = Finsupp.single u 1 := by
  classical
  have hx : x ≠ 0 := by rintro rfl; simp at h
  obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hsplit := Finsupp.single_add_erase u x
  have hd : x.degree = x u + (x.erase u).degree := by
    conv_lhs => rw [← hsplit]
    rw [map_add, Finsupp.degree_single]
  have hu1 : 1 ≤ x u := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)
  have he : (x.erase u).degree = 0 := by omega
  have hxu : x u = 1 := by omega
  refine ⟨u, ?_⟩
  rw [← hsplit, (Finsupp.degree_eq_zero_iff _).mp he, add_zero, hxu]

theorem mem_vars_sq_of {f : MvPolynomial (Fin 8) K} (h0 : eval 0 f = 0)
    (h1 : ∀ u, eval 0 (pderiv u f) = 0) : f ∈ M8 ^ 2 := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | hx
  · have : x = 0 := (Finsupp.degree_eq_zero_iff x).mp (by omega)
    rw [this, ← eval_zero_eq_coeff, h0]
  · obtain ⟨u, rfl⟩ := degree_eq_one' hx
    have := h1 u
    rw [eval_zero_eq_coeff, coeff_pderiv] at this
    simpa using this

theorem homogeneousComponent_mem_pow (n : ℕ) (f : MvPolynomial (Fin 8) K) :
    homogeneousComponent n f ∈ M8 ^ n := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · omega
  · rfl

theorem sub_sum_homogeneousComponent_mem_pow (n : ℕ) (f : MvPolynomial (Fin 8) K) :
    f - ∑ k ∈ Finset.range n, homogeneousComponent k f ∈ M8 ^ n := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [coeff_sub, coeff_sum]
  simp only [coeff_homogeneousComponent]
  rw [Finset.sum_ite_eq (Finset.range n) x.degree (fun _ ↦ f.coeff x)]
  simp [hx]

theorem mul_mem_pow {a b : MvPolynomial (Fin 8) K} {i j : ℕ} (ha : a ∈ M8 ^ i) (hb : b ∈ M8 ^ j) :
    a * b ∈ M8 ^ (i + j) := by
  rw [pow_add]; exact Ideal.mul_mem_mul ha hb

theorem X_mem_vars (u : Fin 8) : (X u : MvPolynomial (Fin 8) K) ∈ M8 :=
  Ideal.subset_span ⟨u, rfl⟩

end Taylor

/-! ## Lemma 56.3 -/

section L563

local notation "M8" => idealOfVars (Fin 8) K

/-- The slots `(X₀, X₃, X₆)` of the level variables `(a₀, a₁, a₂)`. -/
def emb036 : Fin 3 → Fin 8 := ![0, 3, 6]

theorem emb036_injective : Function.Injective emb036 := by decide

theorem eval_loPt_rename_emb036 (a : Fin 3 → K) (s : K) (q : MvPolynomial (Fin 3) K) :
    eval (loPt (a 0) (a 1) (a 2) s) (rename emb036 q) = eval a q := by
  have e : loPt (a 0) (a 1) (a 2) s ∘ emb036 = a := by funext i; fin_cases i <;> rfl
  rw [eval_rename, e]

theorem pderiv_rename_emb036 (q : MvPolynomial (Fin 3) K) (h1 : pderiv 1 q = 0)
    (h2 : pderiv 2 q = 0) (u : Fin 8) :
    pderiv u (rename emb036 q) = if u = 0 then rename emb036 (pderiv 0 q) else 0 := by
  rw [pderiv_rename_sum, Fin.sum_univ_three]
  fin_cases u <;> simp [emb036, h1, h2]

theorem notMem_vars_rename_emb036 {q : MvPolynomial (Fin 3) K} (h1 : (1 : Fin 3) ∉ q.vars)
    (h2 : (2 : Fin 3) ∉ q.vars) {v : Fin 8} (hv : v ≠ 0) : v ∉ (rename emb036 q).vars := by
  intro h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
  fin_cases i
  · exact hv rfl
  · exact h1 hi
  · exact h2 hi

theorem eval_zero_shiftAlg (p : Fin 8 → K) (f : MvPolynomial (Fin 8) K) :
    eval 0 (shiftAlg p f) = eval p f := by
  rw [eval_shiftAlg]; simp

theorem pderiv_linSum (c : Fin 8 → K) (u : Fin 8) :
    pderiv u (∑ v, C (c v) * X v : MvPolynomial (Fin 8) K) = C (c u) := by
  simp [map_sum, pderiv_X, Pi.single_apply]

/-- **The jet of `W = γ·P − ∂₇P·N` at a point of `Φ`** (proof of Lemma 56.3): if the Hessian at
`(a, e(a))` is `λ_a·(X₇ − ε₀X₀)`, then `W` vanishes to order three there. -/
theorem shift_W_mem [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hα : TypeAlpha R)
    (E : ExitData R) (hD1 : pderiv 1 E.eD = 0) (hD2 : pderiv 2 E.eD = 0)
    (hN1 : pderiv 1 E.eN = 0) (hN2 : pderiv 2 E.eN = 0) (a : Fin 3 → K) (ha : eval a E.eD ≠ 0)
    (he1 : E.exitGrad a 1 = 0) (he2 : E.exitGrad a 2 = 0)
    (hH : homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R) =
      bRule (fun i ↦ E.lamPt a (![1, 2, 4, 5] i)) (E.exitGrad a) 0) :
    shiftAlg (loPt (a 0) (a 1) (a 2) (E.exitAt a))
      (rename emb036 E.eD * R - pderiv 7 R * (rename emb036 E.eD * X 7 + rename emb036 E.eN)) ∈
      M8 ^ 3 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set p := loPt (a 0) (a 1) (a 2) (E.exitAt a) with hp
  set γ := rename emb036 E.eD with hγ
  set δ := rename emb036 E.eN with hδ
  set N := γ * X 7 + δ with hN
  have hQ : trAt p R = shiftAlg p R := trAt_eq_shiftAlg hR p
  set Q2 := homogeneousComponent 2 (shiftAlg p R) with hQ2def
  have hlow := (hess_eq_bRule hR hα E a ha).1
  have hP3 : shiftAlg p R - Q2 ∈ M8 ^ 3 := by
    have h := sub_sum_homogeneousComponent_mem_pow 3 (shiftAlg p R)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, ← hQ,
      hlow 0 (by norm_num), hlow 1 (by norm_num), hQ] at h
    simpa using h
  have hQ2 : Q2 ∈ M8 ^ 2 := homogeneousComponent_mem_pow 2 _
  have hA2 : shiftAlg p (pderiv 7 R) - pderiv 7 Q2 ∈ M8 ^ 2 := by
    rw [← pderiv_shiftAlg, ← map_sub]; exact pderiv_mem_pow 7 2 _ hP3
  have hA1 : pderiv 7 Q2 ∈ M8 ^ 1 := pderiv_mem_pow 7 1 _ hQ2
  have hγ1 : shiftAlg p γ - C (eval a E.eD) ∈ M8 ^ 1 := by
    rw [pow_one]
    refine mem_vars_of_eval_zero ?_
    rw [map_sub, eval_zero_shiftAlg, eval_C, hγ, eval_loPt_rename_emb036, sub_self]
  set L : MvPolynomial (Fin 8) K := ∑ u, C (eval p (pderiv u N)) * X u with hL
  have hNp : eval p N = 0 := by
    rw [hN, map_add, map_mul, hγ, hδ, eval_loPt_rename_emb036, eval_loPt_rename_emb036, eval_X]
    have : p 7 = E.exitAt a := rfl
    rw [this, ExitData.exitAt]
    field_simp
    ring
  have hN2' : shiftAlg p N - L ∈ M8 ^ 2 := by
    refine mem_vars_sq_of ?_ fun u ↦ ?_
    · rw [map_sub, eval_zero_shiftAlg, hNp, hL]; simp
    · rw [map_sub, pderiv_shiftAlg, hL, pderiv_linSum, map_sub, eval_zero_shiftAlg, eval_C,
        sub_self]
  have hL1 : L ∈ M8 ^ 1 := by
    rw [pow_one]
    exact Ideal.sum_mem _ fun u _ ↦ Ideal.mul_mem_left _ _ (X_mem_vars u)
  have k0 : eval a (pderiv 0 E.eD) * E.exitAt a + eval a (pderiv 0 E.eN) =
      -(eval a E.eD * E.exitGrad a 0) := by
    rw [ExitData.exitGrad]; field_simp; ring
  have hLe : L = C (eval a E.eD) * (X 7 - C (E.exitGrad a 0) * X 0) := by
    have dγ := pderiv_rename_emb036 E.eD hD1 hD2
    have dδ := pderiv_rename_emb036 E.eN hN1 hN2
    have h7 : p 7 = E.exitAt a := rfl
    have hc : ∀ u, eval p (pderiv u N) =
        if u = 0 then -(eval a E.eD * E.exitGrad a 0) else if u = 7 then eval a E.eD else 0 := by
      intro u
      rw [hN, map_add, pderiv_mul, hγ, hδ, dγ, dδ, pderiv_X]
      simp only [hp, map_add, map_mul, eval_loPt_rename_emb036]
      fin_cases u <;> simp [Pi.single_apply, eval_loPt_rename_emb036] <;>
        first | linear_combination k0 | (simp [loPt]; linear_combination k0)
    rw [hL]
    simp_rw [hc]
    rw [Fin.sum_univ_eight]
    simp only [Fin.isValue, reduceCtorEq, ↓reduceIte, Fin.reduceEq, map_zero, zero_mul, add_zero,
      zero_add, map_neg, map_mul]
    ring
  have hB : Q2 = (X 7 - C (E.exitGrad a 0) * X 0) * lamLin (fun i ↦ E.lamPt a (![1, 2, 4, 5] i)) := by
    rw [hQ2def, ← hQ, hH]
    simp only [bRule, lamLin, he1, he2, map_zero, zero_mul, sub_zero, Pi.zero_apply, zero_add,
      add_zero, mul_zero]
  have hB7 : pderiv 7 Q2 = lamLin (fun i ↦ E.lamPt a (![1, 2, 4, 5] i)) := by
    rw [hB]
    simp [lamLin, pderiv_X, Pi.single_apply]
  have key : C (eval a E.eD) * Q2 - pderiv 7 Q2 * L = 0 := by
    rw [hLe, hB7, hB]; ring
  have hsplit : shiftAlg p (γ * R - pderiv 7 R * N) =
      (C (eval a E.eD) * Q2 - pderiv 7 Q2 * L) +
      (C (eval a E.eD) * (shiftAlg p R - Q2) + (shiftAlg p γ - C (eval a E.eD)) * Q2 +
        (shiftAlg p γ - C (eval a E.eD)) * (shiftAlg p R - Q2) -
        pderiv 7 Q2 * (shiftAlg p N - L) - (shiftAlg p (pderiv 7 R) - pderiv 7 Q2) * L -
        (shiftAlg p (pderiv 7 R) - pderiv 7 Q2) * (shiftAlg p N - L)) := by
    rw [map_sub, map_mul, map_mul]; ring
  rw [hsplit, key, zero_add]
  refine sub_mem (sub_mem (sub_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact Ideal.mul_mem_left _ _ hP3
  · exact mul_mem_pow hγ1 hQ2
  · exact Ideal.mul_mem_left _ _ hP3
  · exact mul_mem_pow hA1 hN2'
  · exact mul_mem_pow hA2 hL1
  · exact Ideal.pow_le_pow_right (by norm_num) (mul_mem_pow hA2 hN2')

/-- Order three at `0` after the shift: the value, the gradient and the Hessian vanish at `p`. -/
theorem eval_jet_of_shift_mem {W : MvPolynomial (Fin 8) K} {p : Fin 8 → K}
    (h : shiftAlg p W ∈ M8 ^ 3) :
    eval p W = 0 ∧ (∀ k, eval p (pderiv k W) = 0) ∧ ∀ k l, eval p (pderiv l (pderiv k W)) = 0 := by
  have hM : ∀ {n : ℕ} {f : MvPolynomial (Fin 8) K}, n ≠ 0 → f ∈ M8 ^ n → eval 0 f = 0 :=
    fun hn hf ↦ eval_zero_of_mem_vars (Ideal.pow_le_self hn hf)
  refine ⟨?_, fun k ↦ ?_, fun k l ↦ ?_⟩
  · rw [← eval_zero_shiftAlg]; exact hM (by norm_num) h
  · rw [← eval_zero_shiftAlg, ← pderiv_shiftAlg]; exact hM (by norm_num) (pderiv_mem_pow k 2 _ h)
  · rw [← eval_zero_shiftAlg, ← pderiv_shiftAlg, ← pderiv_shiftAlg]
    exact hM (by norm_num) (pderiv_mem_pow l 1 _ (pderiv_mem_pow k 2 _ h))


/-- `rename emb036` keeps a coprime pair coprime when the first entry is free of `a₁, a₂`. -/
theorem isRelPrime_rename_emb036 {p q : MvPolynomial (Fin 3) K} (hp : p ≠ 0) (hc : IsRelPrime p q)
    (h1 : (1 : Fin 3) ∉ p.vars) (h2 : (2 : Fin 3) ∉ p.vars) :
    IsRelPrime (rename emb036 p) (rename emb036 q) := by
  intro d hdp hdq
  have hp' : rename emb036 p ≠ 0 := fun h0 ↦ hp (rename_injective _ emb036_injective
    (by rw [h0, map_zero]))
  have hv : ∀ v ∈ d.vars, v = 0 := by
    intro v hv
    by_contra hv0
    obtain ⟨r, hr⟩ := hdp
    have hd0 : d ≠ 0 := by rintro rfl; exact hp' (by rw [hr, zero_mul])
    have hr0 : r ≠ 0 := by rintro rfl; exact hp' (by rw [hr, mul_zero])
    have e := degreeOf_mul_eq (n := v) hd0 hr0
    rw [← hr, degreeOf_eq_zero_of_notMem (notMem_vars_rename_emb036 h1 h2 hv0)] at e
    exact mem_vars_iff_degreeOf_ne_zero.mp hv (by omega)
  set ρ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval ![X 0, 0, 0, X 1, 0, 0, X 2, 0] with hρ
  have hρr : ∀ f, ρ (rename emb036 f) = f := by
    intro f
    rw [hρ, aeval_rename]
    have e : (![X 0, 0, 0, X 1, 0, 0, X 2, 0] ∘ emb036 : Fin 3 → MvPolynomial (Fin 3) K) = X := by
      funext i; fin_cases i <;> rfl
    rw [e, aeval_X_left_apply]
  have hu : IsUnit (ρ d) := hc (by simpa [hρr] using map_dvd ρ hdp) (by simpa [hρr] using map_dvd ρ hdq)
  have hd : rename emb036 (ρ d) = d := by
    have := hom_congr_vars (f₁ := ((rename emb036).comp ρ : MvPolynomial (Fin 8) K →ₐ[K] _).toRingHom)
      (f₂ := RingHom.id _) (p₁ := d) (p₂ := d) (RingHom.ext fun r ↦ by simp)
      (fun i hi _ ↦ by obtain rfl := hv i hi; simp [hρ, emb036]) rfl
    simpa using this
  rw [← hd]; exact hu.map _

theorem notMem_three_vars_rename_levelMap {F : MvPolynomial (Fin 8) K} (h : (7 : Fin 8) ∉ F.vars) :
    (3 : Fin 4) ∉ (rename levelMap F).vars := by
  intro h3
  obtain ⟨v, hv, hv3⟩ := Finset.mem_image.mp (vars_rename _ _ h3)
  by_cases h7 : v = 7
  · exact h (h7 ▸ hv)
  · exact levelMap_ne_three v h7 hv3

/-- **Lemma 56.3** (characteristic zero). -/
theorem lemma56_3 [CharZero K] : Lemma56_3 (K := K) := by
  intro R hR _ _ _ h1 E hD ⟨g, hg, hgen⟩
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hα := h1.1
  have hg' : g * E.eD ≠ 0 := mul_ne_zero hg hD
  have hpt : ∀ a, eval a (g * E.eD) ≠ 0 → eval a g ≠ 0 ∧ eval a E.eD ≠ 0 := fun a ha ↦ by
    rw [map_mul] at ha; exact ⟨left_ne_zero_of_mul ha, right_ne_zero_of_mul ha⟩
  -- the exit does not depend on `a₁, a₂`
  have wr : ∀ i : Fin 3, (∀ a, eval a g ≠ 0 → E.exitGrad a i = 0) →
      pderiv i E.eN * E.eD - E.eN * pderiv i E.eD = 0 := by
    intro i hi
    refine eq_zero_of_generic hg' fun a ha ↦ ?_
    obtain ⟨hga, hDa⟩ := hpt a ha
    have h0 := hi a hga
    rw [ExitData.exitGrad, ExitData.exitAt] at h0
    field_simp at h0
    rw [map_sub, map_mul, map_mul]
    linear_combination -h0
  obtain ⟨n1, d1⟩ := pderiv_eq_zero_of_wr E.cop (wr 1 fun a ha ↦ (hgen a ha).1)
  obtain ⟨n2, d2⟩ := pderiv_eq_zero_of_wr E.cop (wr 2 fun a ha ↦ (hgen a ha).2.1)
  set γ := rename emb036 E.eD with hγ
  set δ := rename emb036 E.eN with hδ
  set N := γ * X 7 + δ with hN
  set W := γ * R - pderiv 7 R * N with hW
  have hγv : ∀ v : Fin 8, v ≠ 0 → v ∉ γ.vars := fun v hv ↦
    notMem_vars_rename_emb036 (notMem_vars_of_pderiv_eq_zero d1)
      (notMem_vars_of_pderiv_eq_zero d2) hv
  have hδv : ∀ v : Fin 8, v ≠ 0 → v ∉ δ.vars := fun v hv ↦
    notMem_vars_rename_emb036 (notMem_vars_of_pderiv_eq_zero n1)
      (notMem_vars_of_pderiv_eq_zero n2) hv
  have hA : ∀ v, Aff v R := fun v ↦ aff_of_degreeOf_le (hR v)
  obtain ⟨hRe, hA7⟩ := (hA 7).eq
  have hWe : W = γ * (R - X 7 * pderiv 7 R) - δ * pderiv 7 R := by rw [hW, hN]; ring
  have hB7 : (7 : Fin 8) ∉ (R - X 7 * pderiv 7 R).vars := by
    rw [show R - X 7 * pderiv 7 R = zs 7 R by linear_combination hRe]
    exact notMem_vars_zs_self 7 R
  have hW7 : (7 : Fin 8) ∉ W.vars := by
    rw [hWe]
    exact notMem_vars_sub (notMem_vars_mul' (hγv 7 (by decide)) hB7)
      (notMem_vars_mul' (hδv 7 (by decide)) hA7)
  have hWaff : ∀ v : Fin 8, v ≠ 0 → v ≠ 7 → Aff v W := by
    intro v hv0 hv7
    rw [hWe]
    exact aff_sub (aff_mul_free (hγv v hv0) (aff_sub (hA v) (aff_X_mul (Ne.symm hv7)
      (aff_pderiv 7 (hA v))))) (aff_mul_free (hδv v hv0) (aff_pderiv 7 (hA v)))
  -- the jet of `W` vanishes at the generic point of `Φ`
  have hjet : ∀ a, eval a (g * E.eD) ≠ 0 →
      eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) W = 0 ∧
      (∀ k, eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv k W) = 0) ∧
      ∀ k l, eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv l (pderiv k W)) = 0 := by
    intro a ha
    obtain ⟨hga, hDa⟩ := hpt a ha
    obtain ⟨he1, he2, hH⟩ := hgen a hga
    exact eval_jet_of_shift_mem (shift_W_mem hR hα E d1 d2 n1 n2 a hDa he1 he2 hH)
  have hlev : ∀ F : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ F.vars →
      (∀ a, eval a (g * E.eD) ≠ 0 → eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) F = 0) →
      tauB 1 2 3 (tauB 4 5 6 F) = 0 := by
    intro F hF7 hF
    refine tauB_tauB_eq_zero_of_rename
      (eq_zero_of_generic_level hg' (notMem_three_vars_rename_levelMap hF7) E.exitAt
        fun a ha ↦ ?_)
    rw [eval_rename, ← loPt_eq_zlev]
    exact hF a ha
  have hW0 : W = 0 := eq_zero_of_jet2 hWaff (hlev W hW7 fun a ha ↦ (hjet a ha).1)
    (fun k ↦ hlev _ (notMem_vars_pderiv k hW7) fun a ha ↦ (hjet a ha).2.1 k)
    (fun k l ↦ hlev _ (notMem_vars_pderiv l (notMem_vars_pderiv k hW7))
      fun a ha ↦ (hjet a ha).2.2 k l)
  -- `N ∣ γ·R` and `N` is coprime to `γ`
  have hdvd : N ∣ γ * R := ⟨pderiv 7 R, by linear_combination hW0⟩
  have hcop : IsRelPrime γ δ :=
    (isRelPrime_rename_emb036 hD E.cop.symm (notMem_vars_of_pderiv_eq_zero d1)
      (notMem_vars_of_pderiv_eq_zero d2))
  have hNγ : IsRelPrime N γ := by
    intro d hdN hdγ
    refine hcop hdγ ?_
    have : δ = N - X 7 * γ := by rw [hN]; ring
    rw [this]
    exact dvd_sub hdN (dvd_mul_of_dvd_right hdγ _)
  have hγ0 : γ ≠ 0 := fun h0 ↦ hD (rename_injective _ emb036_injective
    (by rw [← hγ, h0, map_zero]))
  exact ⟨γ, δ, fun v hv ↦ ⟨hγv v hv, hδv v hv⟩, Or.inl hγ0, hNγ.dvd_of_dvd_mul_left hdvd⟩

end L563

/-! ## Lemma 56.5 -/

section L565

/-- **Lemma 56.5** (the exit depends on `a₂` only): if `ε′₀ = ε′₁ = 0` at the upper point
`a′ = (a₁, a₂, e(a))` for generic `a`, then `eN`, `eD` are free of `a₀` and `a₁`.
(The paper adds: `e = φ(a₂)` is a Möbius map or a constant; that part is `Lemma56_5Mob`.) -/
def Lemma56_5 : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), E.eD ≠ 0 →
  Generic3 (fun a : Fin 3 → K ↦ E.exitGrad ![a 1, a 2, E.exitAt a] 0 = 0 ∧
    E.exitGrad ![a 1, a 2, E.exitAt a] 1 = 0) →
  pderiv 0 E.eN = 0 ∧ pderiv 0 E.eD = 0 ∧ pderiv 1 E.eN = 0 ∧ pderiv 1 E.eD = 0

/-- The Möbius part of Lemma 56.5 (not proved here): for a rule of order one outside sub-case
(C), an exit free of `a₀, a₁` has `eN`, `eD` of degree `≤ 1` in `a₂` (the level-two gradient
components are affine in `a₂` and `y`). -/
def Lemma56_5Mob : Prop := ∀ R : MvPolynomial (Fin 8) K, PolyMA R → OrderOne R → ¬ SubC R →
  ∀ E : ExitData R, E.eD ≠ 0 →
  pderiv 0 E.eN = 0 → pderiv 0 E.eD = 0 → pderiv 1 E.eN = 0 → pderiv 1 E.eD = 0 →
  E.eN.degreeOf 2 ≤ 1 ∧ E.eD.degreeOf 2 ≤ 1

variable [CharZero K]

/-- The cleared value of `∂ᵢe` at a point. -/
theorem wr_eval_of_exitGrad {R : MvPolynomial (Fin 8) K} (E : ExitData R) (b : Fin 3 → K)
    (hb : eval b E.eD ≠ 0) (i : Fin 3) (h : E.exitGrad b i = 0) :
    eval b (pderiv i E.eN * E.eD - E.eN * pderiv i E.eD) = 0 := by
  rw [ExitData.exitGrad, ExitData.exitAt] at h
  field_simp at h
  rw [map_sub, map_mul, map_mul]
  linear_combination -h

/-- **A generic identity at the upper point** holds in `K(a)`. -/
theorem aeval_upPt_eq_zero_of_generic {R : MvPolynomial (Fin 8) K} (E : ExitData R)
    (hD : E.eD ≠ 0) {g F : MvPolynomial (Fin 3) K} (hg : g ≠ 0)
    (h : ∀ a, eval a g ≠ 0 → eval a E.eD ≠ 0 → eval ![a 1, a 2, E.exitAt a] F = 0) :
    aeval E.upPt F = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  by_contra hF
  obtain ⟨g1, hg1, hgen⟩ := exists_generic_exit E hD F hF
  have hne : g * g1 ≠ 0 := mul_ne_zero hg hg1
  obtain ⟨a, ha⟩ : ∃ a, eval a (g * g1) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (MvPolynomial.funext fun a ↦ by rw [hc a, map_zero])
  rw [map_mul] at ha
  obtain ⟨h1, h2⟩ := hgen a (right_ne_zero_of_mul ha)
  exact h2 (h a (left_ne_zero_of_mul ha) h1)

private theorem aeval_wr_upPt {R : MvPolynomial (Fin 8) K} (E : ExitData R) (hD : E.eD ≠ 0)
    {g : MvPolynomial (Fin 3) K} (hg : g ≠ 0) (i : Fin 3)
    (h : ∀ a, eval a g ≠ 0 → E.exitGrad ![a 1, a 2, E.exitAt a] i = 0) :
    aeval E.upPt ((pderiv i E.eN * E.eD - E.eN * pderiv i E.eD) * E.eD) = 0 := by
  refine aeval_upPt_eq_zero_of_generic E hD hg fun a ha _ ↦ ?_
  rw [map_mul]
  by_cases h0 : eval ![a 1, a 2, E.exitAt a] E.eD = 0
  · rw [h0, mul_zero]
  · rw [wr_eval_of_exitGrad E _ h0 i (h a ha), zero_mul]

/-- **Lemma 56.5** (characteristic zero). -/
theorem lemma56_5 : Lemma56_5 (K := K) := by
  intro R E hD ⟨g, hg, hgen⟩
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K))
  have hDf : algebraMap _ (FractionRing (MvPolynomial (Fin 3) K)) E.eD ≠ 0 :=
    fun h ↦ hD (hinj (by rw [h, map_zero]))
  -- `∂₀e ≡ 0`
  have w0 : pderiv 0 E.eN * E.eD - E.eN * pderiv 0 E.eD = 0 := by
    by_contra hW
    have h := aeval_wr_upPt E hD hg 0 fun a ha ↦ (hgen a ha).1
    have h2 := E.eq_zero_of_aeval_upPt hD hW h
    exact hW ((mul_eq_zero.mp h2).resolve_right hD)
  obtain ⟨n0, d0⟩ := pderiv_eq_zero_of_wr E.cop w0
  -- `∂₁e ≡ 0`
  have w1 : pderiv 1 E.eN * E.eD - E.eN * pderiv 1 E.eD = 0 := by
    by_contra hW
    set F := (pderiv 1 E.eN * E.eD - E.eN * pderiv 1 E.eD) * E.eD with hF
    have h := aeval_wr_upPt E hD hg 1 fun a ha ↦ (hgen a ha).2
    have hF0 : (0 : Fin 3) ∉ F.vars := by
      have nN := notMem_vars_of_pderiv_eq_zero n0
      have nD := notMem_vars_of_pderiv_eq_zero d0
      exact notMem_vars_mul' (notMem_vars_sub (notMem_vars_mul' (notMem_vars_pderiv 1 nN) nD)
        (notMem_vars_mul' nN (notMem_vars_pderiv 1 nD))) nD
    set F' : MvPolynomial (Fin 2) K := aeval ![0, X 0, X 1] F with hF'
    have back : aeval ![(X 1 : MvPolynomial (Fin 3) K), X 2] F' = F := by
      rw [hF', ← AlgHom.comp_apply, comp_aeval]
      have := hom_congr_vars
        (f₁ := (aeval fun i ↦ aeval ![(X 1 : MvPolynomial (Fin 3) K), X 2]
          ((![0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) K) i)).toRingHom)
        (f₂ := RingHom.id _) (p₁ := F) (p₂ := F) (RingHom.ext fun r ↦ by simp)
        (fun i hi _ ↦ by
          fin_cases i
          · exact absurd hi hF0
          · simp
          · simp) rfl
      simpa using this
    have hev : aeval ![algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K))
        (X 2), algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) (-E.eN) /
        algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) E.eD] F' = 0 := by
      have e : aeval E.upPt (aeval ![(X 1 : MvPolynomial (Fin 3) K), X 2] F') =
          aeval (fun i ↦ aeval E.upPt ((![X 1, X 2] : Fin 2 → MvPolynomial (Fin 3) K) i)) F' := by
        rw [← AlgHom.comp_apply, comp_aeval]
      rw [← h, ← hF, ← back, e]
      refine congrArg (fun f ↦ aeval f F') (funext fun i ↦ ?_)
      fin_cases i
      · simp [ExitData.upPt]
      · simp [ExitData.upPt, ExitData.exit, neg_div]
    have hW' : pderiv 1 (-E.eN) * E.eD - (-E.eN) * pderiv 1 E.eD ≠ 0 := by
      intro h0; apply hW; rw [map_neg] at h0; linear_combination -h0
    have hz := eq_zero_of_aeval_exit2 hD hW' hev
    have : F = 0 := by rw [← back, hz, map_zero]
    exact hW ((mul_eq_zero.mp this).resolve_right hD)
  obtain ⟨n1, d1⟩ := pderiv_eq_zero_of_wr E.cop w1
  exact ⟨n0, d0, n1, d1⟩

end L565

/-! ## Theorems 56.6 and 63.1 (statements) -/

section T631

/-- **Theorem 63.1** (Theorem 56.6 without the regularity hypothesis). Sub-case (B) (`¬ SubC`).
Let `s ∈ {4, 5, 6}`, the
exit `e = φ(a₂)` with `φ` not constant (`eN`, `eD` free of `a₀`, `a₁`, nonzero `∂₂`-Wronskian),
`λ ≢ 0` on the upper points, and for generic `a` the Hessian at `(a, e(a))` equal to
`(X₇ − φ′(a₂)X_s)·λ_a` (`φ′(a₂) = ∂₂e(a)`, `λ_a = lamLin (eD(a)·λ_v(a))`). Then
`γ(X_s)X₇ + δ(X_s)` divides `R` with `γ ≠ 0`. -/
def Thm63_1 : Prop := ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R →
  R.vars = Finset.univ → GenericAgree (evalP R) → OrderOne R → ¬ SubC R →
  ∀ E : ExitData R, E.eD ≠ 0 → ∀ s ∈ ({4, 5, 6} : Finset (Fin 8)),
  pderiv 0 E.eN = 0 → pderiv 0 E.eD = 0 → pderiv 1 E.eN = 0 → pderiv 1 E.eD = 0 →
  pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD ≠ 0 →
  ¬ (∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v) →
  Generic3 (fun a : Fin 3 → K ↦
    homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R) =
      (X 7 - C (E.exitGrad a 2) * X s) * lamLin (fun i ↦ E.lamPt a (![1, 2, 4, 5] i))) →
  ∃ γ δ : MvPolynomial (Fin 8) K, (∀ v, v ≠ s → v ∉ γ.vars ∧ v ∉ δ.vars) ∧ γ ≠ 0 ∧
    (γ * X 7 + δ) ∣ R

/-- **Theorem 56.6**, the case `s = 5` (both upper cubes it uses are regular by Lemma 56.2, so no
regularity hypothesis is needed). The cases `s = 4, 6` with their regularity hypotheses are
contained in `Thm63_1`. -/
def Thm56_6 : Prop := ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R →
  R.vars = Finset.univ → GenericAgree (evalP R) → OrderOne R → ¬ SubC R →
  ∀ E : ExitData R, E.eD ≠ 0 →
  pderiv 0 E.eN = 0 → pderiv 0 E.eD = 0 → pderiv 1 E.eN = 0 → pderiv 1 E.eD = 0 →
  pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD ≠ 0 →
  ¬ (∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v) →
  Generic3 (fun a : Fin 3 → K ↦
    homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R) =
      (X 7 - C (E.exitGrad a 2) * X 5) * lamLin (fun i ↦ E.lamPt a (![1, 2, 4, 5] i))) →
  ∃ γ δ : MvPolynomial (Fin 8) K, (∀ v, v ≠ 5 → v ∉ γ.vars ∧ v ∉ δ.vars) ∧ γ ≠ 0 ∧
    (γ * X 7 + δ) ∣ R

theorem thm56_6_of_thm63_1 (h : Thm63_1 (K := K)) : Thm56_6 (K := K) :=
  fun R hR hI hv hG h1 hC E hD h0N h0D h1N h1D hW hU hH ↦
    h R hR hI hv hG h1 hC E hD 5 (by decide) h0N h0D h1N h1D hW hU hH

end T631

end

end IntegrableSystems.CubeType.O2ConjS1
