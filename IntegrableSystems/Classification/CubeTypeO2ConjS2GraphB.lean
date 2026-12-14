module

public import IntegrableSystems.Classification.CubeTypeO2ConjS2L196

/-!
# A rule whose root is free of `z₀, z₁`: the factorisation `S = g · b` with `b` a graph (O2F-42, piece 2)

For `S` multi-affine in `z₀, …, z₃` with `∂₃S ≠ 0` whose root in `z₃` involves neither `z₀` nor `z₁`
(`RootFree S 0`, `RootFree S 1`), `graphB_factor` gives `S = g · b` with `b` a `GraphB` and `g` free of
`z₃`. As in `root_factor_dichotomy` (O2F-39) the proof uses the gcd of the two `z₃`-coefficients
`S⁰ = g p`, `S¹ = g q` (`p, q` relatively prime), which are then free of `z₀, z₁, z₃`, hence affine in
`z₂`. In the non-constant-root case `g` is also free of `z₂` (Proposition 17.3: `S₁ = c₁(z₀, z₁) b(z₂, z₃)`);
in the constant-root case `b = q z₃ + s` and `g` may involve `z₂`.

Not claimed: anything about the cube families of Proposition 19.1.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K]

/-- A polynomial in `z₂` alone, of degree at most one, is `a z₂ + b`. -/
theorem exists_lin2 {p : MvPolynomial (Fin 4) K} (hv : ∀ v ∈ p.vars, v = 2)
    (hd : p.degreeOf 2 ≤ 1) : ∃ a b : K, p = C a * X 2 + C b := by
  classical
  obtain ⟨he, h2⟩ := (aff_of_degreeOf_le hd).eq
  have ha : (pderiv 2 p).vars = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun v hm => ?_
    by_cases hv2 : v = 2
    · exact h2 (hv2 ▸ hm)
    · exact hv2 ((hv v) (by
        by_contra hn
        exact (notMem_vars_pderiv 2 hn : v ∉ (pderiv 2 p).vars) hm) |> fun h => absurd h hv2)
  have hb : (zs 2 p).vars = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun v hm => ?_
    by_cases hv2 : v = 2
    · exact notMem_vars_zs_self 2 p (hv2 ▸ hm)
    · have : v ∉ p.vars := fun h => hv2 (hv v h)
      exact notMem_vars_zs this hm
  rw [vars_eq_empty_iff_eq_C] at ha hb
  obtain ⟨a0, ha'⟩ : ∃ a0, pderiv 2 p = C a0 := ⟨_, ha⟩
  obtain ⟨b0, hb'⟩ : ∃ b0, zs 2 p = C b0 := ⟨_, hb⟩
  exact ⟨a0, b0, by rw [he, ha', hb']; ring⟩

theorem graphB_factor {S : MvPolynomial (Fin 4) K} (hf : MA4 S) (h0 : RootFree S 0)
    (h1 : RootFree S 1) (hf1 : pderiv 3 S ≠ 0) :
    ∃ g b : MvPolynomial (Fin 4) K, S = g * b ∧ GraphB b ∧ (3 : Fin 4) ∉ g.vars ∧
      ((2 : Fin 4) ∈ g.vars → ∃ q s : K, q ≠ 0 ∧ b = C q * X 3 + C s) := by
  classical
  obtain ⟨hdec, h3⟩ := (aff_of_degreeOf_le (hf 3)).eq
  have h30 : (3 : Fin 4) ∉ (zs 3 S).vars := notMem_vars_zs_self 3 S
  obtain ⟨g, p, q, hp, hq, hrel, hg⟩ := exists_coprime_split (zs 3 S) (pderiv 3 S) hf1
  have hq0 : q ≠ 0 := fun h => hf1 (by rw [hq, h, mul_zero])
  have hS0 : S ≠ 0 := fun h => hf1 (by rw [h, map_zero])
  have key : ∀ v : Fin 4, (v = 0 ∨ v = 1) → RootFree S v → v ∉ p.vars ∧ v ∉ q.vars := by
    intro v hv hr
    have hv3 : v ≠ 3 := by rcases hv with rfl | rfl <;> decide
    have hAv : Aff v S := aff_of_degreeOf_le (hf v)
    have e0 := (aff_zs (Ne.symm hv3) hAv).degreeOf_le
    have e1 := (aff_pderiv 3 hAv).degreeOf_le
    refine notMem_vars_of_rootFree_coprime hg hrel (hp ▸ e0) (hq ▸ e1) ?_
    unfold RootFree at hr
    rw [hp, hq] at hr
    exact hr
  have k0 := key 0 (Or.inl rfl) h0
  have k1 := key 1 (Or.inr rfl) h1
  have p3 : (3 : Fin 4) ∉ p.vars := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · exact (notMem_vars_factors hp hg hp0 h30).2
  have q3 : (3 : Fin 4) ∉ q.vars := (notMem_vars_factors hq hg hq0 h3).2
  have g3 : (3 : Fin 4) ∉ g.vars := (notMem_vars_factors hq hg hq0 h3).1
  have hfeq : S = g * (p + X 3 * q) := by
    calc S = X 3 * pderiv 3 S + zs 3 S := hdec
      _ = g * (p + X 3 * q) := by rw [hp, hq]; ring
  -- `p, q` live in `z₂` alone
  have pv : ∀ v ∈ p.vars, v = 2 := fun v hv => by
    fin_cases v
    · exact absurd hv k0.1
    · exact absurd hv k1.1
    · rfl
    · exact absurd hv p3
  have qv : ∀ v ∈ q.vars, v = 2 := fun v hv => by
    fin_cases v
    · exact absurd hv k0.2
    · exact absurd hv k1.2
    · rfl
    · exact absurd hv q3
  have hA2 : Aff 2 S := aff_of_degreeOf_le (hf 2)
  have pd : p.degreeOf 2 ≤ 1 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · have := (aff_zs (by decide : (3 : Fin 4) ≠ 2) hA2).degreeOf_le
      rw [hp, degreeOf_mul_eq hg hp0] at this
      omega
  have qd : q.degreeOf 2 ≤ 1 := by
    have := (aff_pderiv 3 hA2).degreeOf_le
    rw [hq, degreeOf_mul_eq hg hq0] at this
    omega
  obtain ⟨r, s, hps⟩ := exists_lin2 pv pd
  obtain ⟨pp, qq, hqq⟩ := exists_lin2 qv qd
  by_cases hin : (2 : Fin 4) ∈ p.vars ∨ (2 : Fin 4) ∈ q.vars
  · -- non-constant root: `g` is free of `z₂`
    have hb0 : (p + X 3 * q) ≠ 0 := right_ne_zero_of_mul (hfeq ▸ hS0)
    have hb : (2 : Fin 4) ∈ (p + X 3 * q).vars := by
      by_contra hn
      have e1 : zs 3 (p + X 3 * q) = p := by
        rw [map_add, map_mul, zs_eq_self p3, zs_X_self, zero_mul, add_zero]
      have e2 : pderiv 3 (p + X 3 * q) = q := by
        rw [map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars p3,
          pderiv_eq_zero_of_notMem_vars q3]
        ring
      have n1 : (2 : Fin 4) ∉ p.vars := e1 ▸ notMem_vars_zs hn
      have n2 : (2 : Fin 4) ∉ q.vars := e2 ▸ notMem_vars_pderiv 3 hn
      tauto
    have g2 : (2 : Fin 4) ∉ g.vars := by
      have hdeg := hf 2
      rw [hfeq, degreeOf_mul_eq hg hb0] at hdeg
      have := degreeOf_pos_of_mem_vars hb
      intro hm
      have := degreeOf_pos_of_mem_vars hm
      omega
    have hbeq : p + X 3 * q = (C pp * X 2 + C qq) * X 3 + (C r * X 2 + C s) := by
      rw [hps, hqq]; ring
    refine ⟨g, p + X 3 * q, hfeq, ?_, g3, fun h => absurd h g2⟩
    rw [hbeq]
    refine ⟨pp, qq, r, s, rfl, ?_⟩
    by_cases hdet : pp * s - qq * r = 0
    · right
      -- `p = t q`
      have hqne : pp ≠ 0 ∨ qq ≠ 0 := by
        by_contra hn
        push Not at hn
        apply hq0
        rw [hqq, hn.1, hn.2]; simp
      obtain ⟨t, ht1, ht2⟩ : ∃ t : K, r = t * pp ∧ s = t * qq := by
        by_cases hqq0 : qq = 0
        · have hpp : pp ≠ 0 := hqne.resolve_right (not_not.mpr hqq0)
          refine ⟨r / pp, by field_simp, ?_⟩
          have : pp * s = 0 := by rw [hqq0] at hdet; linear_combination hdet
          have hs : s = 0 := (mul_eq_zero.mp this).resolve_left hpp
          rw [hs, hqq0]; ring
        · refine ⟨s / qq, ?_, by field_simp⟩
          have : qq * r = pp * s := by linear_combination -hdet
          field_simp
          linear_combination this
      have hpt : p = C t * q := by
        rw [hps, hqq, ht1, ht2]; simp only [map_mul]; ring
      have hu : IsUnit q := hrel (show q ∣ p from ⟨C t, by rw [hpt]; ring⟩) dvd_rfl
      -- a unit `q = pp z₂ + qq` is constant
      have hu' := hu.map (MvPolynomial.aeval (R := K) (fun i : Fin 4 =>
        if i = 2 then (Polynomial.X : Polynomial K) else 0))
      rw [hqq] at hu'
      simp only [map_add, map_mul, aeval_C, aeval_X, if_true] at hu'
      simp only [Polynomial.algebraMap_eq] at hu'
      have hdeg := Polynomial.isUnit_iff_degree_eq_zero.mp hu'
      have hpp0 : pp = 0 := by
        by_contra hne
        have : (Polynomial.C pp * Polynomial.X + Polynomial.C qq : Polynomial K).degree = 1 := by
          exact Polynomial.degree_linear hne
        rw [this] at hdeg
        norm_num at hdeg
      have hqq0 : qq ≠ 0 := by
        rcases hqne with h | h
        · exact absurd hpp0 h
        · exact h
      exact ⟨hpp0, by rw [ht1, hpp0]; ring, hqq0⟩
    · exact Or.inl hdet
  · push Not at hin
    have hr : r = 0 := by
      have h := pderiv_eq_zero_of_notMem_vars (i := 2) hin.1
      rw [hps] at h
      simpa [pderiv_X_self] using h
    have hpp : pp = 0 := by
      have h := pderiv_eq_zero_of_notMem_vars (i := 2) hin.2
      rw [hqq] at h
      simpa [pderiv_X_self] using h
    have hqq0 : qq ≠ 0 := by
      intro h
      apply hq0
      rw [hqq, hpp, h]; simp
    refine ⟨g, p + X 3 * q, hfeq, ?_, g3, fun _ => ⟨qq, s, hqq0, ?_⟩⟩
    · have : p + X 3 * q = (C 0 * X 2 + C qq) * X 3 + (C 0 * X 2 + C s) := by
        rw [hps, hqq, hr, hpp]; simp; ring
      rw [this]
      exact ⟨0, qq, 0, s, rfl, Or.inr ⟨rfl, rfl, hqq0⟩⟩
    · rw [hps, hqq, hr, hpp]; simp; ring

end

end IntegrableSystems.CubeType.O2ConjS2
