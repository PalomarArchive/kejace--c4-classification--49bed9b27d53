module

public import IntegrableSystems.Classification.CubeTypeO2ConjS2Defs
public import IntegrableSystems.Classification.CubeTypeO2ConjSFamily
public import IntegrableSystems.Classification.CubeTypeO2W2Linear

/-!
# Lemma 19.6 (Case J: two root-free directions)

Ticket O2F-39. `RootFree f 1 ∧ RootFree f 2` forces `f` to be a multiple of a polynomial in
`z₁, z₂` and a polynomial in `z₀, z₃`, or to have a constant root, or to be free of `z₃`:
`root_factor_dichotomy`. This is proved here directly, in any characteristic, by the gcd of the two
`z₃`-coefficients `f⁰, f¹` (`f⁰ = g p`, `f¹ = g q`, `p, q` relatively prime): the cleared condition
`f⁰ ∂ₖf¹ = f¹ ∂ₖf⁰` forces `p ∣ ∂ₖp`, `q ∣ ∂ₖq`, and multi-affinity then makes `p, q` free of `zₖ`.
Then `w2Poly (jF f) = rename b · w2Poly (jF g)`: the second factor vanishes at the constant point (so
is a non-unit) and the first is a non-unit by full support, contradicting irreducibility
(`lemma196`). The three branches avoid the uniqueness of the normal form (O2F-31).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K]

/-- A multi-affine polynomial dividing its own derivative in the variable is free of it. -/
theorem notMem_vars_of_dvd_pderiv {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ K} {v : σ}
    (hp : p.degreeOf v ≤ 1) (h : p ∣ pderiv v p) : v ∉ p.vars := by
  by_cases hp0 : p = 0
  · simp [hp0]
  obtain ⟨he, hv⟩ := (aff_of_degreeOf_le hp).eq
  by_cases hd : pderiv v p = 0
  · rw [hd, mul_zero, zero_add] at he
    rw [he]
    exact notMem_vars_zs_self v p
  · obtain ⟨t, ht⟩ := h
    have ht0 : t ≠ 0 := right_ne_zero_of_mul (ht ▸ hd)
    have h1 := degreeOf_mul_eq (n := v) hp0 ht0
    rw [← ht, degreeOf_eq_zero_of_notMem hv] at h1
    intro hm
    have := degreeOf_pos_of_mem_vars hm
    omega

/-- The cleared root-freeness of `g p, g q` with `p, q` relatively prime frees `p, q` of the
variable. -/
theorem notMem_vars_of_rootFree_coprime {v : Fin 4} {g p q : MvPolynomial (Fin 4) K} (hg : g ≠ 0)
    (hrel : IsRelPrime p q) (hp : (g * p).degreeOf v ≤ 1) (hq : (g * q).degreeOf v ≤ 1)
    (h : (g * p) * pderiv v (g * q) = (g * q) * pderiv v (g * p)) :
    v ∉ p.vars ∧ v ∉ q.vars := by
  have hcancel : p * pderiv v q = q * pderiv v p := by
    have h0 : (g * g) * (p * pderiv v q - q * pderiv v p) = 0 := by
      simp only [pderiv_mul] at h
      linear_combination h
    have hgg : g * g ≠ 0 := mul_ne_zero hg hg
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hgg)
  constructor
  · by_cases hp0 : p = 0
    · simp [hp0]
    have : p.degreeOf v ≤ 1 := by
      have := degreeOf_mul_eq (n := v) hg hp0
      omega
    refine notMem_vars_of_dvd_pderiv this ?_
    exact hrel.dvd_of_dvd_mul_left ⟨pderiv v q, hcancel.symm⟩
  · by_cases hq0 : q = 0
    · simp [hq0]
    have : q.degreeOf v ≤ 1 := by
      have := degreeOf_mul_eq (n := v) hg hq0
      omega
    refine notMem_vars_of_dvd_pderiv this ?_
    exact hrel.symm.dvd_of_dvd_mul_left ⟨pderiv v p, hcancel⟩

private theorem fin4_a : ∀ v : Fin 4, v ≠ 0 → v ≠ 3 → v = 1 ∨ v = 2 := by decide

private theorem fin4_b : ∀ v : Fin 4, v ≠ 1 → v ≠ 2 → v = 0 ∨ v = 3 := by decide

/-- A common factor: `a = g p`, `b = g q` with `p, q` relatively prime. -/
theorem exists_coprime_split (a b : MvPolynomial (Fin 4) K) (hb : b ≠ 0) :
    ∃ g p q : MvPolynomial (Fin 4) K, a = g * p ∧ b = g * q ∧ IsRelPrime p q ∧ g ≠ 0 := by
  let _ : GCDMonoid (MvPolynomial (Fin 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨p, q, hp, hq, hu⟩ := extract_gcd a b
  refine ⟨gcd a b, p, q, hp, hq, gcd_isUnit_iff_isRelPrime.mp hu, ?_⟩
  intro h0
  rw [h0, zero_mul] at hq
  exact hb hq

theorem notMem_vars_factors {σ : Type*} [DecidableEq σ] {g p h : MvPolynomial σ K} {v : σ} (hh : h = g * p)
    (hg : g ≠ 0) (hp : p ≠ 0) (hv : v ∉ h.vars) : v ∉ g.vars ∧ v ∉ p.vars := by
  have h0 := degreeOf_eq_zero_of_notMem hv
  rw [hh, degreeOf_mul_eq hg hp] at h0
  exact ⟨fun hm => by have := degreeOf_pos_of_mem_vars hm; omega,
    fun hm => by have := degreeOf_pos_of_mem_vars hm; omega⟩

/-- **Root-free in `z₁` and `z₂`**: constant root, or `f = g(z₁, z₂) b(z₀, z₃)`, or free of `z₃`
(the latter excluded by the hypothesis `pderiv 3 f ≠ 0`). -/
theorem root_factor_dichotomy {f : MvPolynomial (Fin 4) K} (hf : MA4 f) (h1 : RootFree f 1)
    (h2 : RootFree f 2) (hf1 : pderiv 3 f ≠ 0) :
    (∃ c : K, (X 3 - C c) ∣ f) ∨
    ∃ g b : MvPolynomial (Fin 4) K, f = g * b ∧ (∀ v ∈ g.vars, v = 1 ∨ v = 2) ∧
      ∀ v ∈ b.vars, v = 0 ∨ v = 3 := by
  classical
  obtain ⟨hdec, h3⟩ := (aff_of_degreeOf_le (hf 3)).eq
  have h30 : (3 : Fin 4) ∉ (zs 3 f).vars := notMem_vars_zs_self 3 f
  obtain ⟨g, p, q, hp, hq, hrel, hg⟩ := exists_coprime_split (zs 3 f) (pderiv 3 f) hf1
  have hq0 : q ≠ 0 := fun h => hf1 (by rw [hq, h, mul_zero])
  have hf0 : f ≠ 0 := fun h => hf1 (by rw [h, map_zero])
  -- the cleared root conditions free `p, q` of `z₁, z₂`
  have key : ∀ v : Fin 4, (v = 1 ∨ v = 2) → RootFree f v → v ∉ p.vars ∧ v ∉ q.vars := by
    intro v hv hr
    have hv3 : v ≠ 3 := by rcases hv with rfl | rfl <;> decide
    have hAv : Aff v f := aff_of_degreeOf_le (hf v)
    have e0 := (aff_zs (Ne.symm hv3) hAv).degreeOf_le
    have e1 := (aff_pderiv 3 hAv).degreeOf_le
    refine notMem_vars_of_rootFree_coprime hg hrel (hp ▸ e0) (hq ▸ e1) ?_
    unfold RootFree at hr
    rw [hp, hq] at hr
    exact hr
  have k1 := key 1 (Or.inl rfl) h1
  have k2 := key 2 (Or.inr rfl) h2
  have p3 : (3 : Fin 4) ∉ p.vars := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · exact (notMem_vars_factors hp hg hp0 h30).2
  have q3 : (3 : Fin 4) ∉ q.vars := (notMem_vars_factors hq hg hq0 h3).2
  have g3 : (3 : Fin 4) ∉ g.vars := (notMem_vars_factors hq hg hq0 h3).1
  have hfeq : f = g * (p + X 3 * q) := by
    calc f = X 3 * pderiv 3 f + zs 3 f := hdec
      _ = g * (p + X 3 * q) := by rw [hp, hq]; ring
  by_cases h0 : (0 : Fin 4) ∈ p.vars ∨ (0 : Fin 4) ∈ q.vars
  · right
    refine ⟨g, p + X 3 * q, hfeq, ?_, ?_⟩
    · -- g is free of z₀, z₃
      have hb0 : (p + X 3 * q) ≠ 0 := right_ne_zero_of_mul (hfeq ▸ hf0)
      have hb : (0 : Fin 4) ∈ (p + X 3 * q).vars := by
        by_contra hn
        have e1 : zs 3 (p + X 3 * q) = p := by
          rw [map_add, map_mul, zs_eq_self p3, zs_X_self, zero_mul, add_zero]
        have e2 : pderiv 3 (p + X 3 * q) = q := by
          rw [map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars p3,
            pderiv_eq_zero_of_notMem_vars q3]
          ring
        have n1 : (0 : Fin 4) ∉ p.vars := e1 ▸ notMem_vars_zs hn
        have n2 : (0 : Fin 4) ∉ q.vars := e2 ▸ notMem_vars_pderiv 3 hn
        tauto
      have hdeg := hf 0
      rw [hfeq, degreeOf_mul_eq hg hb0] at hdeg
      have := degreeOf_pos_of_mem_vars hb
      have hg0 : g.degreeOf 0 = 0 := by omega
      intro v hv
      have hv0 : v ≠ 0 := by
        rintro rfl
        have := degreeOf_pos_of_mem_vars hv
        omega
      have hv3 : v ≠ 3 := by rintro rfl; exact g3 hv
      exact fin4_a v hv0 hv3
    · intro v hv
      have := (vars_add_subset p (X 3 * q)) hv
      have hmem : v ∈ p.vars ∨ v ∈ (X 3 * q).vars := by simpa using this
      rcases hmem with hm | hm
      · have hv1 : v ≠ 1 := by rintro rfl; exact k1.1 hm
        have hv2 : v ≠ 2 := by rintro rfl; exact k2.1 hm
        exact fin4_b v hv1 hv2
      · have := (vars_mul (X 3) q) hm
        rcases Finset.mem_union.mp this with hm' | hm'
        · simp at hm'
          exact Or.inr hm'
        · have hv1 : v ≠ 1 := by rintro rfl; exact k1.2 hm'
          have hv2 : v ≠ 2 := by rintro rfl; exact k2.2 hm'
          exact fin4_b v hv1 hv2
  · left
    push Not at h0
    have pv : p.vars = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      fin_cases v
      · exact h0.1 hv
      · exact k1.1 hv
      · exact k2.1 hv
      · exact p3 hv
    have qv : q.vars = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      fin_cases v
      · exact h0.2 hv
      · exact k1.2 hv
      · exact k2.2 hv
      · exact q3 hv
    rw [vars_eq_empty_iff_eq_C] at pv qv
    set a := p.coeff 0
    set b := q.coeff 0
    have hb : b ≠ 0 := by
      intro hb0
      apply hq0
      rw [qv, hb0, map_zero]
    refine ⟨-(a / b), g * C b, ?_⟩
    rw [hfeq, pv, qv]
    have hc : -(a / b) * b = -a := by field_simp
    have : (C a + X 3 * C b : MvPolynomial (Fin 4) K) = (X 3 - C (-(a / b))) * C b := by
      calc (C a + X 3 * C b : MvPolynomial (Fin 4) K) = X 3 * C b - C (-(a / b) * b) := by
            rw [hc, map_neg]; ring
        _ = _ := by rw [map_mul]; ring
    rw [this]
    ring

/-! ## The normal form of a product `g(z₁, z₂) b(z₀, z₃)` -/

theorem rename_levelArgs_of_vars {b : MvPolynomial (Fin 4) K} (hb : ∀ v ∈ b.vars, v = 0 ∨ v = 3)
    (a c : Fin 2) : rename (levelArgs a c) b = rename (levelArgs 0 0) b := by
  have := hom_congr_vars (f₁ := (rename (levelArgs a c) : MvPolynomial (Fin 4) K →ₐ[K] _).toRingHom)
    (f₂ := (rename (levelArgs 0 0) : MvPolynomial (Fin 4) K →ₐ[K] _).toRingHom) (p₁ := b) (p₂ := b)
    (by ext; simp) (fun i hi _ => by rcases hb i hi with rfl | rfl <;> simp [levelArgs]) rfl
  simpa using this

theorem w2Poly_jF_mul {g b : MvPolynomial (Fin 4) K} (hb : ∀ v ∈ b.vars, v = 0 ∨ v = 3) :
    w2Poly (jF (g * b)) = rename (levelArgs 0 0) b * w2Poly (jF g) := by
  unfold w2Poly jF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← rename_levelArgs_of_vars hb a c, map_mul, map_mul, map_mul]
  ring

/-- The constant point is a zero of every normal form. -/
theorem eval_one_w2Poly (F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) :
    eval (fun _ => (1 : K)) (w2Poly F) = 0 := by
  simp [w2Poly, dl, dl', Fin.sum_univ_two]

theorem notMem_vars_w2Poly {F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K} {s : Fin 8}
    (hdl : ∀ a, s ∉ (dl a : MvPolynomial (Fin 8) K).vars)
    (hdl' : ∀ a, s ∉ (dl' a : MvPolynomial (Fin 8) K).vars)
    (hF : ∀ a c, ∀ x ∈ (F a c).vars, levelArgs a c x ≠ s) : s ∉ (w2Poly F).vars := by
  classical
  intro h
  unfold w2Poly at h
  obtain ⟨a, -, h⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h)
  obtain ⟨c, -, h⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h)
  rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
  · rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
    · exact hdl a h
    · exact hdl' c h
  · obtain ⟨x, hx, hxs⟩ := Finset.mem_image.mp (vars_rename _ _ h)
    exact hF a c x hx hxs

theorem vars_jF_subset {f : MvPolynomial (Fin 4) K} {a c : Fin 2} {x : Fin 4}
    (h : x ∈ (jF f a c).vars) : x ∈ f.vars := by
  classical
  unfold jF at h
  rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
  · simp at h
  · exact h

theorem vars_dl_subset (a : Fin 2) {x : Fin 8} (h : x ∈ (dl a : MvPolynomial (Fin 8) K).vars) :
    x = 1 ∨ x = 2 ∨ x = 3 := by
  classical
  fin_cases a
  · have h' : x ∈ (X 1 - X 3 : MvPolynomial (Fin 8) K).vars := by simpa [dl] using h
    have := (vars_sub_subset (p := (X 1 : MvPolynomial (Fin 8) K)) (q := X 3)) h'
    simp at this
    omega
  · have h' : x ∈ (X 2 - X 3 : MvPolynomial (Fin 8) K).vars := by simpa [dl] using h
    have := (vars_sub_subset (p := (X 2 : MvPolynomial (Fin 8) K)) (q := X 3)) h'
    simp at this
    omega

theorem vars_dl'_subset (a : Fin 2) {x : Fin 8} (h : x ∈ (dl' a : MvPolynomial (Fin 8) K).vars) :
    x = 4 ∨ x = 5 ∨ x = 6 := by
  classical
  fin_cases a
  · have h' : x ∈ (X 4 - X 6 : MvPolynomial (Fin 8) K).vars := by simpa [dl'] using h
    have := (vars_sub_subset (p := (X 4 : MvPolynomial (Fin 8) K)) (q := X 6)) h'
    simp at this
    omega
  · have h' : x ∈ (X 5 - X 6 : MvPolynomial (Fin 8) K).vars := by simpa [dl'] using h
    have := (vars_sub_subset (p := (X 5 : MvPolynomial (Fin 8) K)) (q := X 6)) h'
    simp at this
    omega

private theorem degreeOf_eq_zero_of_isUnit' {σ : Type*} {q : MvPolynomial σ K} (hq : IsUnit q)
    (v : σ) : q.degreeOf v = 0 := by
  obtain ⟨r, hr⟩ := hq.exists_right_inv
  have hq0 : q ≠ 0 := left_ne_zero_of_mul_eq_one hr
  have hr0 : r ≠ 0 := right_ne_zero_of_mul_eq_one hr
  have := degreeOf_mul_eq (n := v) hq0 hr0
  rw [hr] at this
  simp at this
  omega

/-- **Lemma 19.6.** A Case J rule whose root is free of `z₁` and `z₂` is not a good rule. -/
theorem lemma196 : Lemma196 (K := K) := by
  classical
  intro f hf h1 h2 hgood
  obtain ⟨hpma, hirr, hvars, hga⟩ := hgood
  by_cases hf1 : pderiv 3 f = 0
  · -- `f` is free of `z₃`, so `R` is free of `X₇`
    have h3 : (3 : Fin 4) ∉ f.vars := by
      obtain ⟨he, -⟩ := (aff_of_degreeOf_le (hf 3)).eq
      rw [hf1, mul_zero, zero_add] at he
      rw [he]
      exact notMem_vars_zs_self 3 f
    have h7 : (7 : Fin 8) ∉ (w2Poly (jF f)).vars := by
      refine notMem_vars_w2Poly (s := 7) (fun a h => ?_) (fun a h => ?_) (fun a c x hx => ?_)
      · rcases vars_dl_subset a h with h | h | h <;> exact absurd h (by decide)
      · rcases vars_dl'_subset a h with h | h | h <;> exact absurd h (by decide)
      · have hx3 : x ≠ 3 := fun e => h3 (e ▸ vars_jF_subset hx)
        fin_cases a <;> fin_cases c <;> fin_cases x <;> simp_all [levelArgs, barSlot, barSlot']
    exact h7 (hvars ▸ Finset.mem_univ _)
  · rcases root_factor_dichotomy hf h1 h2 hf1 with ⟨c, hc⟩ | ⟨g, b, hfgb, hg, hb⟩
    · exact not_goodRule_of_X7_sub_dvd (X7_sub_dvd_w2Poly (c := c)
        (fun a c' => (hc.mul_left _ : (X 3 - C c) ∣ C (O2ConjS.jT a c') * f)))
        ⟨hpma, hirr, hvars, hga⟩
    · have hR : w2Poly (jF f) = rename (levelArgs 0 0) b * w2Poly (jF g) := by
        rw [hfgb]; exact w2Poly_jF_mul hb
      rcases hirr.isUnit_or_isUnit hR with hu | hu
      · -- `rename b` is a unit: then `R` is free of `X₀`
        have h0 : (0 : Fin 8) ∉ (w2Poly (jF g)).vars := by
          refine notMem_vars_w2Poly (s := 0) (fun a h => ?_) (fun a h => ?_) (fun a c x hx => ?_)
          · rcases vars_dl_subset a h with h | h | h <;> exact absurd h (by decide)
          · rcases vars_dl'_subset a h with h | h | h <;> exact absurd h (by decide)
          · have hx' := hg x (vars_jF_subset hx)
            clear hx
            fin_cases a <;> fin_cases c <;> rcases hx' with rfl | rfl <;>
              simp [levelArgs, barSlot, barSlot']
        have hpos := degreeOf_pos_of_mem_vars (hvars ▸ Finset.mem_univ (0 : Fin 8) :
          (0 : Fin 8) ∈ (w2Poly (jF f)).vars)
        have hle := degreeOf_mul_le (0 : Fin 8) (rename (levelArgs 0 0) b) (w2Poly (jF g))
        rw [← hR, degreeOf_eq_zero_of_isUnit' hu, degreeOf_eq_zero_of_notMem h0] at hle
        omega
      · -- the second factor vanishes at the constant point
        have := (hu.map (MvPolynomial.eval (fun _ => (1 : K)))).ne_zero
        exact this (eval_one_w2Poly _)

end

end IntegrableSystems.CubeType.O2ConjS2
