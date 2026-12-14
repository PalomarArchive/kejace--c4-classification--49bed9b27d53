module

public import IntegrableSystems.Classification.CubeTypeO2MainConditionalCore

/-!
# The level ideal, and Theorem 13 of the jet tower

Tickets O2F-10, O2F-11, O2F-12 of `docs/formalization/o2-tickets.json`; notes
`docs/conjectures/o2-jet-tower.md` §16.1 (Theorem 13).

* `levelIdeal`: the ideal `(X₁ − X₃, X₂ − X₃, X₄ − X₆, X₅ − X₆)` of the level subspace `Λ̃`;
  `typeAlpha_iff_mem_levelIdeal`: type (α) is membership in it.
* `eq_zero_of_mem_levelIdeal_pow_three` (Theorem 13 (1)): no nonzero multiaffine polynomial lies
  in `levelIdeal ^ 3`.
* `exists_w2Poly_of_mem` (Theorem 13 (2)): every multiaffine polynomial of `levelIdeal ^ 2` is
  `w2Poly F = Σ_{a,b} Δ_a Δ′_b F_{ab}(X₀, X_ā, X′_b̄, X₇)` with multiaffine `F_{ab}`;
  `w2Poly_mem`: conversely every `w2Poly F` lies in `levelIdeal ^ 2`.

Method (characteristic free): a polynomial of degree at most one in `X_i, X_j, X_c` is written in
the eight block coefficients (`exp3`); vanishing on `X_i = X_j = X_c` gives the block normal form
`(X_i − X_c)·cA + (X_j − X_c)·cB` (`block_decomp`), and vanishing to order two there forces zero
(`block_zero`). Applied to the blocks `(1, 2, 3)` and `(4, 5, 6)`; a derivative lowers the power
of an ideal by one (`pderiv_mem_pow`).

Not claimed: uniqueness of the normal form (the 64-dimensionality of `W₂`), Theorem 13 (3),
Conjecture S, O2.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2LevelIdeal

open Function MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional

noncomputable section

/-! ## Project-local Mathlib supplement — substitutions, degree one, block normal forms -/

section General

variable {σ K : Type*} [DecidableEq σ] [Field K]


/-! ## Substitutions and free variables -/

/-- Substituting `0` for `X i`. -/
def zs (i : σ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K := aeval (update X i 0)

theorem notMem_vars_aeval {k : σ} {g : σ → MvPolynomial σ K} {p : MvPolynomial σ K}
    (hg : ∀ l ∈ p.vars, k ∉ (g l).vars) : k ∉ (aeval g p).vars := by
  rw [aeval_eq_bind₁]
  intro h
  obtain ⟨l, hl, hkl⟩ := Finset.mem_biUnion.mp (vars_bind₁ g p h)
  exact hg l hl hkl

theorem aeval_eq_self {g : σ → MvPolynomial σ K} {p : MvPolynomial σ K}
    (h : ∀ l ∈ p.vars, g l = X l) : aeval g p = p := by
  have := hom_congr_vars (f₁ := (aeval g : MvPolynomial σ K →ₐ[K] _).toRingHom)
    (f₂ := RingHom.id _) (p₁ := p) (p₂ := p) (RingHom.ext fun r => by simp)
    (fun i hi _ => by simp [h i hi]) rfl
  simpa using this

theorem zs_eq_self {i : σ} {p : MvPolynomial σ K} (h : i ∉ p.vars) : zs i p = p :=
  aeval_eq_self fun l hl => update_of_ne (by rintro rfl; exact h hl) _ _

theorem zs_X_self (i : σ) : zs i (X i : MvPolynomial σ K) = 0 := by simp [zs]

theorem notMem_vars_zs_self (i : σ) (p : MvPolynomial σ K) : i ∉ (zs i p).vars :=
  notMem_vars_aeval fun l _ => by
    by_cases hl : l = i
    · subst hl; simp
    · rw [update_of_ne hl, vars_X]; simp [Ne.symm hl]

theorem notMem_vars_zs {i k : σ} {p : MvPolynomial σ K} (h : k ∉ p.vars) :
    k ∉ (zs i p).vars :=
  notMem_vars_aeval fun l hl => by
    by_cases hli : l = i
    · subst hli; simp
    · rw [update_of_ne hli, vars_X]; simp only [Finset.mem_singleton]; rintro rfl; exact h hl

theorem notMem_vars_pderiv {k : σ} (l : σ) {p : MvPolynomial σ K} (hp : k ∉ p.vars) :
    k ∉ (pderiv l p).vars := by
  intro h
  rw [mem_vars_iff_mem_support] at h
  obtain ⟨m, hm, hkm⟩ := h
  apply hp
  rw [mem_vars_iff_mem_support]
  refine ⟨m + Finsupp.single l 1, ?_, ?_⟩
  · rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  · rw [Finsupp.mem_support_iff] at hkm ⊢
    rw [Finsupp.add_apply]; omega

theorem notMem_vars_X_mul {k j : σ} (hkj : k ≠ j) {p : MvPolynomial σ K} (hp : k ∉ p.vars) :
    k ∉ (X j * p).vars := by
  intro hm
  rcases Finset.mem_union.mp (vars_mul _ _ hm) with h | h
  · rw [vars_X, Finset.mem_singleton] at h; exact hkj h
  · exact hp h

theorem notMem_vars_add {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p + q).vars := fun hm => (Finset.mem_union.mp (vars_add_subset _ _ hm)).elim hp hq

theorem notMem_vars_sub {k : σ} {p q : MvPolynomial σ K} (hp : k ∉ p.vars) (hq : k ∉ q.vars) :
    k ∉ (p - q).vars := fun hm => (Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) hm)).elim hp hq

/-! ## Local substitutions -/

/-- `g` fixes `X k`, and no other `g l` contains `X k`. -/
def Loc (k : σ) (g : σ → MvPolynomial σ K) : Prop := g k = X k ∧ ∀ l, l ≠ k → k ∉ (g l).vars

theorem loc_X (k : σ) : Loc k (X : σ → MvPolynomial σ K) :=
  ⟨rfl, fun l hl => by rw [vars_X]; simp [Ne.symm hl]⟩

theorem Loc.update {k i : σ} {g : σ → MvPolynomial σ K} {q : MvPolynomial σ K} (h : Loc k g)
    (hik : i ≠ k) (hq : k ∉ q.vars) : Loc k (Function.update g i q) := by
  refine ⟨by rw [update_of_ne (Ne.symm hik)]; exact h.1, fun l hl => ?_⟩
  by_cases hli : l = i
  · subst hli; rwa [update_self]
  · rw [update_of_ne hli]; exact h.2 l hl

theorem loc_zs {k i : σ} (hik : i ≠ k) : Loc k (update (X : σ → MvPolynomial σ K) i 0) :=
  (loc_X k).update hik (by simp)

theorem Loc.notMem {k : σ} {g : σ → MvPolynomial σ K} (h : Loc k g) {p : MvPolynomial σ K}
    (hp : k ∉ p.vars) : k ∉ (aeval g p).vars :=
  notMem_vars_aeval fun l hl => h.2 l (by rintro rfl; exact hp hl)

theorem pderiv_aeval_comm {k : σ} {g : σ → MvPolynomial σ K} (h : Loc k g)
    (p : MvPolynomial σ K) : pderiv k (aeval g p) = aeval g (pderiv k p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih =>
    simp only [map_mul, pderiv_mul, ih, aeval_X, map_add]
    by_cases hn : n = k
    · subst hn; simp [h.1]
    · rw [pderiv_eq_zero_of_notMem_vars (h.2 n hn), pderiv_X_of_ne hn]; simp

theorem aeval_zs_comm {i : σ} {g : σ → MvPolynomial σ K} (h : Loc i g) (p : MvPolynomial σ K) :
    aeval g (zs i p) = zs i (aeval g p) := by
  have key : (aeval g).comp (zs i) = (zs i).comp (aeval g) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, zs, aeval_X]
    by_cases hl : l = i
    · subst hl; simp [h.1]
    · rw [update_of_ne hl, aeval_X]
      exact (aeval_eq_self fun m hm => update_of_ne (by rintro rfl; exact h.2 l hl hm) _ _).symm
  exact AlgHom.congr_fun key p

/-! ## Degree at most one -/

/-- Degree at most one in `X k`, as an explicit decomposition. -/
def Aff (k : σ) (p : MvPolynomial σ K) : Prop :=
  ∃ a b : MvPolynomial σ K, k ∉ a.vars ∧ k ∉ b.vars ∧ p = X k * a + b

theorem Aff.eq {k : σ} {p : MvPolynomial σ K} (h : Aff k p) :
    p = X k * pderiv k p + zs k p ∧ k ∉ (pderiv k p).vars := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  have h1 : pderiv k (X k * a + b) = a := by
    rw [map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars ha,
      pderiv_eq_zero_of_notMem_vars hb]; ring
  have h2 : zs k (X k * a + b) = b := by
    rw [map_add, map_mul, zs_eq_self ha, zs_eq_self hb, zs_X_self]; ring
  rw [h1, h2]; exact ⟨rfl, ha⟩

theorem aff_aeval {k : σ} {g : σ → MvPolynomial σ K} (hg : Loc k g) {p : MvPolynomial σ K}
    (h : Aff k p) : Aff k (aeval g p) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨aeval g a, aeval g b, hg.notMem ha, hg.notMem hb, by simp [hg.1]⟩

theorem aff_zs {k i : σ} (hik : i ≠ k) {p : MvPolynomial σ K} (h : Aff k p) : Aff k (zs i p) :=
  aff_aeval (loc_zs hik) h

theorem aff_pderiv {k : σ} (l : σ) {p : MvPolynomial σ K} (h : Aff k p) :
    Aff k (pderiv l p) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  by_cases hl : l = k
  · subst hl
    refine ⟨0, a, by simp, ha, ?_⟩
    rw [map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars ha,
      pderiv_eq_zero_of_notMem_vars hb]; ring
  · refine ⟨pderiv l a, pderiv l b, notMem_vars_pderiv l ha,
      notMem_vars_pderiv l hb, ?_⟩
    rw [map_add, pderiv_mul, pderiv_X_of_ne (Ne.symm hl)]; ring

theorem aff_X_mul {k j : σ} (hjk : j ≠ k) {p : MvPolynomial σ K} (h : Aff k p) :
    Aff k (X j * p) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨X j * a, X j * b, notMem_vars_X_mul (Ne.symm hjk) ha,
    notMem_vars_X_mul (Ne.symm hjk) hb, by ring⟩

theorem aff_sub {k : σ} {p q : MvPolynomial σ K} (hp : Aff k p) (hq : Aff k q) :
    Aff k (p - q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp
  obtain ⟨c, d, hc, hd, rfl⟩ := hq
  exact ⟨a - c, b - d, notMem_vars_sub ha hc, notMem_vars_sub hb hd, by ring⟩

theorem aff_of_notMem {k : σ} {p : MvPolynomial σ K} (h : k ∉ p.vars) : Aff k p :=
  ⟨0, p, by simp, h, by ring⟩

theorem aff_X_mul_self {k : σ} {p : MvPolynomial σ K} (h : k ∉ p.vars) : Aff k (X k * p) :=
  ⟨p, 0, h, by simp, by ring⟩

theorem degreeOf_eq_zero_of_notMem {k : σ} {p : MvPolynomial σ K} (h : k ∉ p.vars) :
    p.degreeOf k = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_le_iff]
  intro m hm
  by_contra hne
  exact h ((mem_vars_iff_mem_support k).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr (by omega)⟩)

theorem Aff.degreeOf_le {k : σ} {p : MvPolynomial σ K} (h : Aff k p) : p.degreeOf k ≤ 1 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  refine (degreeOf_add_le k _ _).trans (max_le ?_ (by rw [degreeOf_eq_zero_of_notMem hb]; omega))
  refine (degreeOf_mul_le k _ _).trans ?_
  rw [degreeOf_X_self, degreeOf_eq_zero_of_notMem ha]

theorem aff_of_degreeOf_le {k : σ} {p : MvPolynomial σ K} (hma : p.degreeOf k ≤ 1) :
    Aff k p := by
  classical
  refine ⟨pderiv k p, p - X k * pderiv k p, ?_, ?_, by ring⟩
  · intro hi
    obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support k).1 hi
    rw [mem_support_iff, coeff_pderiv] at hm
    have hmi : 1 ≤ m k := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 him)
    have hc : p.coeff (m + Finsupp.single k 1) = 0 := by
      by_contra hc
      have := monomial_le_degreeOf k (mem_support_iff.2 hc)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
      omega
    exact hm (by rw [hc, zero_mul])
  · intro hi
    obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support k).1 hi
    apply (mem_support_iff.1 hm)
    have hmi : 1 ≤ m k := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 him)
    have hle : Finsupp.single k 1 ≤ m := Finsupp.single_le_iff.2 hmi
    rw [coeff_sub, coeff_X_mul', ite_eq_left_of_eq_true _ _ (eq_true him), coeff_pderiv,
      tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same]
    rcases Nat.lt_or_ge (m k) 2 with h2 | h2
    · have : m k - 1 = 0 := by omega
      rw [this]
      simp
    · have hc : p.coeff m = 0 := by
        by_contra hc
        have := monomial_le_degreeOf k (mem_support_iff.2 hc)
        omega
      rw [hc, zero_mul, sub_zero]

/-! ## Uniqueness of expansions in one variable -/

theorem eq_zero_of_add_X_mul {k : σ} {a q : MvPolynomial σ K} (ha : k ∉ a.vars)
    (h : a + X k * q = 0) : a = 0 ∧ q = 0 := by
  have h1 : a = 0 := by
    have := congrArg (zs k) h
    rwa [map_add, map_mul, zs_X_self, zero_mul, add_zero, zs_eq_self ha, map_zero] at this
  refine ⟨h1, ?_⟩
  rw [h1, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (X_ne_zero k)


/-! ## Two variables: the four coefficients -/

/-- The four coefficients of `q` in the variables `X j`, `X c`. -/
def d00 (j c : σ) (q : MvPolynomial σ K) : MvPolynomial σ K := zs c (zs j q)
def d10 (j c : σ) (q : MvPolynomial σ K) : MvPolynomial σ K := zs c (pderiv j q)
def d01 (j c : σ) (q : MvPolynomial σ K) : MvPolynomial σ K := pderiv c (zs j q)
def d11 (j c : σ) (q : MvPolynomial σ K) : MvPolynomial σ K := pderiv c (pderiv j q)

variable {i j c : σ}

theorem exp2 (hjc : j ≠ c) {q : MvPolynomial σ K} (hj : Aff j q) (hc : Aff c q) :
    q = d00 j c q + X j * d10 j c q + X c * d01 j c q + X j * X c * d11 j c q := by
  have e1 := hj.eq.1
  have e2 := (aff_pderiv j hc).eq.1
  have e3 := (aff_zs hjc hc).eq.1
  unfold d00 d10 d01 d11
  linear_combination e1 + X j * e2 + e3

section dfree
variable {q : MvPolynomial σ K}

theorem d00_j : j ∉ (d00 j c q).vars := notMem_vars_zs (notMem_vars_zs_self j q)
theorem d00_c : c ∉ (d00 j c q).vars := notMem_vars_zs_self c _
theorem d10_j (hj : Aff j q) : j ∉ (d10 j c q).vars := notMem_vars_zs hj.eq.2
theorem d10_c : c ∉ (d10 j c q).vars := notMem_vars_zs_self c _
theorem d01_j : j ∉ (d01 j c q).vars := notMem_vars_pderiv c (notMem_vars_zs_self j q)
theorem d01_c (hjc : j ≠ c) (hc : Aff c q) : c ∉ (d01 j c q).vars := (aff_zs hjc hc).eq.2
theorem d11_j (hj : Aff j q) : j ∉ (d11 j c q).vars := notMem_vars_pderiv c hj.eq.2
theorem d11_c (hc : Aff c q) : c ∉ (d11 j c q).vars := (aff_pderiv j hc).eq.2

theorem d00_free {v : σ} (h : v ∉ q.vars) : v ∉ (d00 j c q).vars :=
  notMem_vars_zs (notMem_vars_zs h)
theorem d10_free {v : σ} (h : v ∉ q.vars) : v ∉ (d10 j c q).vars :=
  notMem_vars_zs (notMem_vars_pderiv j h)
theorem d01_free {v : σ} (h : v ∉ q.vars) : v ∉ (d01 j c q).vars :=
  notMem_vars_pderiv c (notMem_vars_zs h)
theorem d11_free {v : σ} (h : v ∉ q.vars) : v ∉ (d11 j c q).vars :=
  notMem_vars_pderiv c (notMem_vars_pderiv j h)

theorem d00_aff {v : σ} (hjv : j ≠ v) (hcv : c ≠ v) (h : Aff v q) : Aff v (d00 j c q) :=
  aff_zs hcv (aff_zs hjv h)
theorem d10_aff {v : σ} (hcv : c ≠ v) (h : Aff v q) : Aff v (d10 j c q) :=
  aff_zs hcv (aff_pderiv j h)
theorem d01_aff {v : σ} (hjv : j ≠ v) (h : Aff v q) : Aff v (d01 j c q) :=
  aff_pderiv c (aff_zs hjv h)
theorem d11_aff {v : σ} (h : Aff v q) : Aff v (d11 j c q) :=
  aff_pderiv c (aff_pderiv j h)

end dfree

/-! ## A block of three variables -/

/-- Collapsing `X i`, `X j` to `X c`. -/
def tauB (i j c : σ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (update (update X i (X c)) j (X c))

theorem tauB_eq_self {p : MvPolynomial σ K} (hi : i ∉ p.vars) (hj : j ∉ p.vars) :
    tauB i j c p = p :=
  aeval_eq_self fun l hl => by
    rw [update_of_ne (by rintro rfl; exact hj hl), update_of_ne (by rintro rfl; exact hi hl)]

theorem tauB_X_i (hij : i ≠ j) : tauB i j c (X i : MvPolynomial σ K) = X c := by
  simp [tauB, update_of_ne hij]

theorem tauB_X_j : tauB i j c (X j : MvPolynomial σ K) = X c := by simp [tauB]

theorem tauB_X_c (hic : i ≠ c) (hjc : j ≠ c) : tauB i j c (X c : MvPolynomial σ K) = X c := by
  simp [tauB, update_of_ne hic.symm, update_of_ne hjc.symm]

theorem loc_tauB {v : σ} (hiv : i ≠ v) (hjv : j ≠ v) (hcv : c ≠ v) :
    Loc v (update (update X i (X c)) j (X c) : σ → MvPolynomial σ K) :=
  ((loc_X v).update hiv (by rw [vars_X]; simpa using hcv.symm)).update hjv
    (by rw [vars_X]; simpa using hcv.symm)

/-- Free of the three block variables. -/
def FreeB (i j c : σ) (q : MvPolynomial σ K) : Prop := i ∉ q.vars ∧ j ∉ q.vars ∧ c ∉ q.vars

theorem FreeB.add {q r : MvPolynomial σ K} (hq : FreeB i j c q) (hr : FreeB i j c r) :
    FreeB i j c (q + r) :=
  ⟨notMem_vars_add hq.1 hr.1, notMem_vars_add hq.2.1 hr.2.1, notMem_vars_add hq.2.2 hr.2.2⟩

section core

variable {p a0 a1 a2 a3 a12 a13 a23 a123 : MvPolynomial σ K}

theorem core_tau (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c)
    (h0 : FreeB i j c a0) (h1 : FreeB i j c a1) (h2 : FreeB i j c a2) (h3 : FreeB i j c a3)
    (h12 : FreeB i j c a12) (h13 : FreeB i j c a13) (h23 : FreeB i j c a23)
    (h123 : FreeB i j c a123)
    (hp : p = a0 + X i * a1 + X j * a2 + X c * a3 + X i * X j * a12 + X i * X c * a13 +
      X j * X c * a23 + X i * X j * X c * a123)
    (ht : tauB i j c p = 0) :
    a0 = 0 ∧ a1 + a2 + a3 = 0 ∧ a12 + a13 + a23 = 0 ∧ a123 = 0 := by
  have key : tauB i j c p =
      a0 + X c * ((a1 + a2 + a3) + X c * ((a12 + a13 + a23) + X c * a123)) := by
    rw [hp]
    simp only [map_add, map_mul, tauB_X_i hij, tauB_X_j, tauB_X_c hic hjc,
      tauB_eq_self h0.1 h0.2.1, tauB_eq_self h1.1 h1.2.1, tauB_eq_self h2.1 h2.2.1,
      tauB_eq_self h3.1 h3.2.1, tauB_eq_self h12.1 h12.2.1, tauB_eq_self h13.1 h13.2.1,
      tauB_eq_self h23.1 h23.2.1, tauB_eq_self h123.1 h123.2.1]
    ring
  rw [key] at ht
  obtain ⟨r0, ht⟩ := eq_zero_of_add_X_mul h0.2.2 ht
  obtain ⟨r1, ht⟩ := eq_zero_of_add_X_mul ((h1.add h2).add h3).2.2 ht
  obtain ⟨r2, ht⟩ := eq_zero_of_add_X_mul ((h12.add h13).add h23).2.2 ht
  exact ⟨r0, r1, r2, ht⟩

theorem core_decomp (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c)
    (h0 : FreeB i j c a0) (h1 : FreeB i j c a1) (h2 : FreeB i j c a2) (h3 : FreeB i j c a3)
    (h12 : FreeB i j c a12) (h13 : FreeB i j c a13) (h23 : FreeB i j c a23)
    (h123 : FreeB i j c a123)
    (hp : p = a0 + X i * a1 + X j * a2 + X c * a3 + X i * X j * a12 + X i * X c * a13 +
      X j * X c * a23 + X i * X j * X c * a123)
    (ht : tauB i j c p = 0) :
    p = (X i - X c) * (a1 - X j * a23) + (X j - X c) * (a2 - X i * a13) := by
  obtain ⟨r0, r1, r2, r3⟩ := core_tau hij hic hjc h0 h1 h2 h3 h12 h13 h23 h123 hp ht
  linear_combination hp + r0 + X c * r1 + X i * X j * r2 + X i * X j * X c * r3

theorem core_zero (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c)
    (h0 : FreeB i j c a0) (h1 : FreeB i j c a1) (h2 : FreeB i j c a2) (h3 : FreeB i j c a3)
    (h12 : FreeB i j c a12) (h13 : FreeB i j c a13) (h23 : FreeB i j c a23)
    (h123 : FreeB i j c a123)
    (hp : p = a0 + X i * a1 + X j * a2 + X c * a3 + X i * X j * a12 + X i * X c * a13 +
      X j * X c * a23 + X i * X j * X c * a123)
    (ht : tauB i j c p = 0) (hti : tauB i j c (pderiv i p) = 0)
    (htj : tauB i j c (pderiv j p) = 0) : p = 0 := by
  obtain ⟨r0, r1, r2, r3⟩ := core_tau hij hic hjc h0 h1 h2 h3 h12 h13 h23 h123 hp ht
  have hdi : pderiv i p = a1 + X j * a12 + X c * a13 + X j * X c * a123 := by
    rw [hp]
    simp only [map_add, pderiv_mul, pderiv_X_self, pderiv_X_of_ne hij.symm,
      pderiv_X_of_ne hic.symm, pderiv_eq_zero_of_notMem_vars h0.1,
      pderiv_eq_zero_of_notMem_vars h1.1, pderiv_eq_zero_of_notMem_vars h2.1,
      pderiv_eq_zero_of_notMem_vars h3.1, pderiv_eq_zero_of_notMem_vars h12.1,
      pderiv_eq_zero_of_notMem_vars h13.1, pderiv_eq_zero_of_notMem_vars h23.1,
      pderiv_eq_zero_of_notMem_vars h123.1]
    ring
  have hdj : pderiv j p = a2 + X i * a12 + X c * a23 + X i * X c * a123 := by
    rw [hp]
    simp only [map_add, pderiv_mul, pderiv_X_self, pderiv_X_of_ne hij,
      pderiv_X_of_ne hjc.symm, pderiv_eq_zero_of_notMem_vars h0.2.1,
      pderiv_eq_zero_of_notMem_vars h1.2.1, pderiv_eq_zero_of_notMem_vars h2.2.1,
      pderiv_eq_zero_of_notMem_vars h3.2.1, pderiv_eq_zero_of_notMem_vars h12.2.1,
      pderiv_eq_zero_of_notMem_vars h13.2.1, pderiv_eq_zero_of_notMem_vars h23.2.1,
      pderiv_eq_zero_of_notMem_vars h123.2.1]
    ring
  have ki : tauB i j c (pderiv i p) = a1 + X c * ((a12 + a13) + X c * a123) := by
    rw [hdi]
    simp only [map_add, map_mul, tauB_X_j, tauB_X_c hic hjc,
      tauB_eq_self h1.1 h1.2.1, tauB_eq_self h12.1 h12.2.1, tauB_eq_self h13.1 h13.2.1,
      tauB_eq_self h123.1 h123.2.1]
    ring
  have kj : tauB i j c (pderiv j p) = a2 + X c * ((a12 + a23) + X c * a123) := by
    rw [hdj]
    simp only [map_add, map_mul, tauB_X_i hij, tauB_X_c hic hjc,
      tauB_eq_self h2.1 h2.2.1, tauB_eq_self h12.1 h12.2.1, tauB_eq_self h23.1 h23.2.1,
      tauB_eq_self h123.1 h123.2.1]
    ring
  rw [ki] at hti
  rw [kj] at htj
  obtain ⟨s1, hti⟩ := eq_zero_of_add_X_mul h1.2.2 hti
  obtain ⟨s2, hti⟩ := eq_zero_of_add_X_mul (h12.add h13).2.2 hti
  obtain ⟨t1, htj⟩ := eq_zero_of_add_X_mul h2.2.2 htj
  obtain ⟨t2, htj⟩ := eq_zero_of_add_X_mul (h12.add h23).2.2 htj
  have z12 : a12 = 0 := by linear_combination s2 + t2 - r2
  have z13 : a13 = 0 := by linear_combination s2 - z12
  have z23 : a23 = 0 := by linear_combination t2 - z12
  have z3 : a3 = 0 := by linear_combination r1 - s1 - t1
  rw [hp, r0, s1, t1, z3, z12, z13, z23, r3]
  ring

end core

/-! ## The block operators -/

/-- The coefficient of `X i - X c` in the block normal form (free of `X i`, `X c`). -/
def cA (i j c : σ) (p : MvPolynomial σ K) : MvPolynomial σ K :=
  d00 j c (pderiv i p) - X j * d11 j c (zs i p)

/-- The coefficient of `X j - X c` in the block normal form (free of `X j`, `X c`). -/
def cB (i j c : σ) (p : MvPolynomial σ K) : MvPolynomial σ K :=
  d10 j c (zs i p) - X i * d01 j c (pderiv i p)

section blockops

variable {p : MvPolynomial σ K}

theorem exp3 (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) (hi : Aff i p) (hj : Aff j p)
    (hc : Aff c p) :
    p = d00 j c (zs i p) + X i * d00 j c (pderiv i p) + X j * d10 j c (zs i p) +
      X c * d01 j c (zs i p) + X i * X j * d10 j c (pderiv i p) +
      X i * X c * d01 j c (pderiv i p) + X j * X c * d11 j c (zs i p) +
      X i * X j * X c * d11 j c (pderiv i p) := by
  have e := hi.eq.1
  have e1 := exp2 hjc (aff_pderiv i hj) (aff_pderiv i hc)
  have e0 := exp2 hjc (aff_zs hij hj) (aff_zs hic hc)
  linear_combination e + X i * e1 + e0

theorem exp3_free (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) (hi : Aff i p) (hj : Aff j p)
    (hc : Aff c p) :
    FreeB i j c (d00 j c (zs i p)) ∧ FreeB i j c (d00 j c (pderiv i p)) ∧
    FreeB i j c (d10 j c (zs i p)) ∧ FreeB i j c (d01 j c (zs i p)) ∧
    FreeB i j c (d10 j c (pderiv i p)) ∧ FreeB i j c (d01 j c (pderiv i p)) ∧
    FreeB i j c (d11 j c (zs i p)) ∧ FreeB i j c (d11 j c (pderiv i p)) := by
  have f0 : i ∉ (zs i p).vars := notMem_vars_zs_self i p
  have f1 : i ∉ (pderiv i p).vars := hi.eq.2
  have j0 := aff_zs hij hj
  have j1 := aff_pderiv i hj
  have c0 := aff_zs hic hc
  have c1 := aff_pderiv i hc
  exact ⟨⟨d00_free f0, d00_j, d00_c⟩, ⟨d00_free f1, d00_j, d00_c⟩,
    ⟨d10_free f0, d10_j j0, d10_c⟩, ⟨d01_free f0, d01_j, d01_c hjc c0⟩,
    ⟨d10_free f1, d10_j j1, d10_c⟩, ⟨d01_free f1, d01_j, d01_c hjc c1⟩,
    ⟨d11_free f0, d11_j j0, d11_c c0⟩, ⟨d11_free f1, d11_j j1, d11_c c1⟩⟩

/-- **Block normal form**: a polynomial of degree `≤ 1` in `X i, X j, X c` that vanishes on
`X i = X j = X c` is `(X i - X c) · cA + (X j - X c) · cB`. -/
theorem block_decomp (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) (hi : Aff i p) (hj : Aff j p)
    (hc : Aff c p) (ht : tauB i j c p = 0) :
    p = (X i - X c) * cA i j c p + (X j - X c) * cB i j c p := by
  obtain ⟨f0, f1, f2, f3, f12, f13, f23, f123⟩ := exp3_free hij hic hjc hi hj hc
  exact core_decomp hij hic hjc f0 f1 f2 f3 f12 f13 f23 f123 (exp3 hij hic hjc hi hj hc) ht

/-- **No order two in a block**: a polynomial of degree `≤ 1` in `X i, X j, X c` vanishing to
order two on `X i = X j = X c` is zero. -/
theorem block_zero (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) (hi : Aff i p) (hj : Aff j p)
    (hc : Aff c p) (ht : tauB i j c p = 0) (hti : tauB i j c (pderiv i p) = 0)
    (htj : tauB i j c (pderiv j p) = 0) : p = 0 := by
  obtain ⟨f0, f1, f2, f3, f12, f13, f23, f123⟩ := exp3_free hij hic hjc hi hj hc
  exact core_zero hij hic hjc f0 f1 f2 f3 f12 f13 f23 f123 (exp3 hij hic hjc hi hj hc) ht hti htj

theorem cA_i (hij : i ≠ j) (hi : Aff i p) : i ∉ (cA i j c p).vars :=
  notMem_vars_sub (d00_free hi.eq.2) (notMem_vars_X_mul hij (d11_free (notMem_vars_zs_self i p)))

theorem cA_c (hic : i ≠ c) (hjc : j ≠ c) (hc : Aff c p) : c ∉ (cA i j c p).vars :=
  notMem_vars_sub d00_c (notMem_vars_X_mul hjc.symm (d11_c (aff_zs hic hc)))

theorem cA_aff_j (hij : i ≠ j) (hj : Aff j p) : Aff j (cA i j c p) :=
  aff_sub (aff_of_notMem d00_j) (aff_X_mul_self (d11_j (aff_zs hij hj)))

theorem cB_j (hij : i ≠ j) (hj : Aff j p) : j ∉ (cB i j c p).vars :=
  notMem_vars_sub (d10_j (aff_zs hij hj)) (notMem_vars_X_mul hij.symm d01_j)

theorem cB_c (hic : i ≠ c) (hjc : j ≠ c) (hc : Aff c p) : c ∉ (cB i j c p).vars :=
  notMem_vars_sub d10_c (notMem_vars_X_mul hic.symm (d01_c hjc (aff_pderiv i hc)))

theorem cB_aff_i (hi : Aff i p) : Aff i (cB i j c p) :=
  aff_sub (aff_of_notMem (d10_free (notMem_vars_zs_self i p))) (aff_X_mul_self (d01_free hi.eq.2))

theorem cA_free {v : σ} (hjv : j ≠ v) (h : v ∉ p.vars) : v ∉ (cA i j c p).vars :=
  notMem_vars_sub (d00_free (notMem_vars_pderiv i h))
    (notMem_vars_X_mul hjv.symm (d11_free (notMem_vars_zs h)))

theorem cB_free {v : σ} (hiv : i ≠ v) (h : v ∉ p.vars) : v ∉ (cB i j c p).vars :=
  notMem_vars_sub (d10_free (notMem_vars_zs h))
    (notMem_vars_X_mul hiv.symm (d01_free (notMem_vars_pderiv i h)))

theorem cA_aff {v : σ} (hiv : i ≠ v) (hjv : j ≠ v) (hcv : c ≠ v) (h : Aff v p) :
    Aff v (cA i j c p) :=
  aff_sub (d00_aff hjv hcv (aff_pderiv i h)) (aff_X_mul hjv (d11_aff (aff_zs hiv h)))

theorem cB_aff {v : σ} (hiv : i ≠ v) (hjv : j ≠ v) (hcv : c ≠ v) (h : Aff v p) :
    Aff v (cB i j c p) :=
  aff_sub (d10_aff hcv (aff_zs hiv h)) (aff_X_mul hiv (d01_aff hjv (aff_pderiv i h)))

theorem aeval_cA {g : σ → MvPolynomial σ K} (hgi : Loc i g) (hgj : Loc j g) (hgc : Loc c g) :
    aeval g (cA i j c p) = cA i j c (aeval g p) := by
  simp only [cA, d00, d11, map_sub, map_mul, aeval_X, hgj.1, aeval_zs_comm hgc,
    aeval_zs_comm hgj, aeval_zs_comm hgi, ← pderiv_aeval_comm hgc, ← pderiv_aeval_comm hgj,
    ← pderiv_aeval_comm hgi]

theorem aeval_cB {g : σ → MvPolynomial σ K} (hgi : Loc i g) (hgj : Loc j g) (hgc : Loc c g) :
    aeval g (cB i j c p) = cB i j c (aeval g p) := by
  simp only [cB, d10, d01, map_sub, map_mul, aeval_X, hgi.1, aeval_zs_comm hgc,
    aeval_zs_comm hgj, aeval_zs_comm hgi, ← pderiv_aeval_comm hgc, ← pderiv_aeval_comm hgj,
    ← pderiv_aeval_comm hgi]

end blockops

theorem pderiv_tauB_comm {i j c v : σ} (hiv : i ≠ v) (hjv : j ≠ v) (hcv : c ≠ v)
    (p : MvPolynomial σ K) : pderiv v (tauB i j c p) = tauB i j c (pderiv v p) :=
  pderiv_aeval_comm (loc_tauB hiv hjv hcv) p

/-- A polynomial `X u · a + b` with `a`, `b` free of the block, and `X u ↦ X c`, that vanishes
after collapsing the block is zero. -/
theorem eq_zero_of_tauB_eq_zero {i j c u : σ} {γ a b : MvPolynomial σ K} (ha : FreeB i j c a)
    (hb : FreeB i j c b) (hu : tauB i j c (X u : MvPolynomial σ K) = X c) (hγ : γ = X u * a + b)
    (h : tauB i j c γ = 0) : γ = 0 := by
  rw [hγ, map_add, map_mul, hu, tauB_eq_self ha.1 ha.2.1, tauB_eq_self hb.1 hb.2.1,
    add_comm] at h
  obtain ⟨hb0, ha0⟩ := eq_zero_of_add_X_mul hb.2.2 h
  rw [hγ, ha0, hb0]; ring

/-! ## Ideal powers and derivations -/

theorem pderiv_mem_pow {I : Ideal (MvPolynomial σ K)} (k : σ) :
    ∀ n : ℕ, ∀ x ∈ I ^ (n + 1), pderiv k x ∈ I ^ n := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [pderiv_mul]
      refine add_mem (Ideal.mul_mem_left _ _ hb) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul ha (ih b hb)
    · rw [map_add]; exact add_mem hx hy

end General

/-! ## The level ideal (O2F-10) -/

section Level

variable {K : Type*} [Field K]

/-- The **level ideal** `(X₁ − X₃, X₂ − X₃, X₄ − X₆, X₅ − X₆)` of the level subspace `Λ̃`. -/
def levelIdeal : Ideal (MvPolynomial (Fin 8) K) :=
  Ideal.span {X 1 - X 3, X 2 - X 3, X 4 - X 6, X 5 - X 6}

/-- A section of `levelMap`: the level variables `a₀, a₁, a₂, y` sit at `X₀, X₃, X₆, X₇`. -/
def levelSec : Fin 4 → Fin 8 := ![0, 3, 6, 7]

theorem levelSec_injective : Function.Injective levelSec := by decide

/-- Modulo the level ideal, `R` equals its level polynomial put back on `X₀, X₃, X₆, X₇`. -/
theorem sub_rename_levelSec_mem (R : MvPolynomial (Fin 8) K) :
    R - rename levelSec (rename levelMap R) ∈ levelIdeal (K := K) := by
  rw [← Ideal.Quotient.eq, rename_rename]
  have key : (Ideal.Quotient.mkₐ K (levelIdeal (K := K))).comp (rename (levelSec ∘ levelMap)) =
      Ideal.Quotient.mkₐ K (levelIdeal (K := K)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk]
    rw [eq_comm, Ideal.Quotient.eq]
    fin_cases i <;> simp [levelSec, levelMap] <;> exact Ideal.subset_span (by simp)
  have := AlgHom.congr_fun key R
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  exact this.symm

/-- The level map kills the level ideal. -/
theorem rename_levelMap_eq_zero_of_mem {R : MvPolynomial (Fin 8) K}
    (h : R ∈ levelIdeal (K := K)) : rename levelMap R = 0 := by
  have hle : levelIdeal (K := K) ≤
      RingHom.ker (rename levelMap : MvPolynomial (Fin 8) K →ₐ[K] _).toRingHom := by
    rw [levelIdeal, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [levelMap]
  exact (RingHom.mem_ker).mp (hle h)

/-- **Type (α) is membership in the level ideal.** -/
theorem typeAlpha_iff_mem_levelIdeal {R : MvPolynomial (Fin 8) K} :
    TypeAlpha R ↔ R ∈ levelIdeal (K := K) := by
  refine ⟨fun h => ?_, rename_levelMap_eq_zero_of_mem⟩
  have := sub_rename_levelSec_mem R
  rwa [show rename levelMap R = 0 from h, map_zero, sub_zero] at this

end Level

/-! ## Theorem 13 of the jet tower (O2F-11, O2F-12) -/

section Theorem13

variable {K : Type*} [Field K]

/-- The level map followed by `levelSec` is the collapse of both blocks. -/
theorem rename_levelSec_levelMap (p : MvPolynomial (Fin 8) K) :
    rename (levelSec ∘ levelMap) p = tauB 1 2 3 (tauB 4 5 6 p) := by
  have key : (rename (levelSec ∘ levelMap) : MvPolynomial (Fin 8) K →ₐ[K] _) =
      (tauB 1 2 3).comp (tauB 4 5 6) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [tauB, levelSec, levelMap]
  exact AlgHom.congr_fun key p

/-- The two block collapses commute. -/
theorem tauB_comm (p : MvPolynomial (Fin 8) K) :
    tauB 1 2 3 (tauB 4 5 6 p) = tauB 4 5 6 (tauB 1 2 3 p) := by
  have key : ((tauB 1 2 3).comp (tauB 4 5 6) : MvPolynomial (Fin 8) K →ₐ[K] _) =
      (tauB 4 5 6).comp (tauB 1 2 3) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [tauB]
  exact AlgHom.congr_fun key p

/-- Elements of the level ideal vanish after collapsing both blocks. -/
theorem tauB_tauB_eq_zero_of_mem {p : MvPolynomial (Fin 8) K} (h : p ∈ levelIdeal (K := K)) :
    tauB 1 2 3 (tauB 4 5 6 p) = 0 := by
  rw [← rename_levelSec_levelMap, ← rename_rename, rename_levelMap_eq_zero_of_mem h, map_zero]

theorem tauB_two_cA (p : MvPolynomial (Fin 8) K) :
    tauB 4 5 6 (cA 1 2 3 p) = cA 1 2 3 (tauB 4 5 6 p) :=
  aeval_cA (loc_tauB (by decide) (by decide) (by decide))
    (loc_tauB (by decide) (by decide) (by decide)) (loc_tauB (by decide) (by decide) (by decide))

theorem tauB_two_cB (p : MvPolynomial (Fin 8) K) :
    tauB 4 5 6 (cB 1 2 3 p) = cB 1 2 3 (tauB 4 5 6 p) :=
  aeval_cB (loc_tauB (by decide) (by decide) (by decide))
    (loc_tauB (by decide) (by decide) (by decide)) (loc_tauB (by decide) (by decide) (by decide))

/-- Vanishing to order two along `Λ̃` gives vanishing on the first block diagonal. -/
theorem tauB_one_eq_zero {R : MvPolynomial (Fin 8) K} (hR : ∀ v, Aff v R)
    (h0 : tauB 1 2 3 (tauB 4 5 6 R) = 0) (h4 : tauB 1 2 3 (tauB 4 5 6 (pderiv 4 R)) = 0)
    (h5 : tauB 1 2 3 (tauB 4 5 6 (pderiv 5 R)) = 0) : tauB 1 2 3 R = 0 := by
  have l4 : Loc (4 : Fin 8) (update (update X 1 (X 3)) 2 (X 3) : Fin 8 → MvPolynomial (Fin 8) K) :=
    loc_tauB (by decide) (by decide) (by decide)
  have l5 : Loc (5 : Fin 8) (update (update X 1 (X 3)) 2 (X 3) : Fin 8 → MvPolynomial (Fin 8) K) :=
    loc_tauB (by decide) (by decide) (by decide)
  have l6 : Loc (6 : Fin 8) (update (update X 1 (X 3)) 2 (X 3) : Fin 8 → MvPolynomial (Fin 8) K) :=
    loc_tauB (by decide) (by decide) (by decide)
  refine block_zero (i := 4) (j := 5) (c := 6) (by decide) (by decide) (by decide)
    (aff_aeval l4 (hR 4)) (aff_aeval l5 (hR 5)) (aff_aeval l6 (hR 6)) ?_ ?_ ?_
  · rw [← tauB_comm]; exact h0
  · rw [pderiv_tauB_comm (by decide) (by decide) (by decide), ← tauB_comm]; exact h4
  · rw [pderiv_tauB_comm (by decide) (by decide) (by decide), ← tauB_comm]; exact h5

/-- Vanishing to order two along `Λ̃` gives vanishing on the second block diagonal. -/
theorem tauB_two_eq_zero {R : MvPolynomial (Fin 8) K} (hR : ∀ v, Aff v R)
    (h0 : tauB 1 2 3 (tauB 4 5 6 R) = 0) (h1 : tauB 1 2 3 (tauB 4 5 6 (pderiv 1 R)) = 0)
    (h2 : tauB 1 2 3 (tauB 4 5 6 (pderiv 2 R)) = 0) : tauB 4 5 6 R = 0 := by
  have l1 : Loc (1 : Fin 8) (update (update X 4 (X 6)) 5 (X 6) : Fin 8 → MvPolynomial (Fin 8) K) :=
    loc_tauB (by decide) (by decide) (by decide)
  have l2 : Loc (2 : Fin 8) (update (update X 4 (X 6)) 5 (X 6) : Fin 8 → MvPolynomial (Fin 8) K) :=
    loc_tauB (by decide) (by decide) (by decide)
  have l3 : Loc (3 : Fin 8) (update (update X 4 (X 6)) 5 (X 6) : Fin 8 → MvPolynomial (Fin 8) K) :=
    loc_tauB (by decide) (by decide) (by decide)
  refine block_zero (i := 1) (j := 2) (c := 3) (by decide) (by decide) (by decide)
    (aff_aeval l1 (hR 1)) (aff_aeval l2 (hR 2)) (aff_aeval l3 (hR 3)) h0 ?_ ?_
  · rw [pderiv_tauB_comm (by decide) (by decide) (by decide)]; exact h1
  · rw [pderiv_tauB_comm (by decide) (by decide) (by decide)]; exact h2

/-- **The first-block normal form of an element of `levelIdeal ^ 2`.** -/
theorem level_decomp {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h : R ∈ levelIdeal (K := K) ^ 2) :
    tauB 1 2 3 R = 0 ∧ tauB 4 5 6 R = 0 ∧
      R = (X 1 - X 3) * cA 1 2 3 R + (X 2 - X 3) * cB 1 2 3 R := by
  have hA : ∀ v, Aff v R := fun v => aff_of_degreeOf_le (hR v)
  have h0 : tauB 1 2 3 (tauB 4 5 6 R) = 0 :=
    tauB_tauB_eq_zero_of_mem (Ideal.pow_le_self two_ne_zero h)
  have hd : ∀ k, tauB 1 2 3 (tauB 4 5 6 (pderiv k R)) = 0 := fun k =>
    tauB_tauB_eq_zero_of_mem (by simpa using pderiv_mem_pow k 1 R h)
  have t1 := tauB_one_eq_zero hA h0 (hd 4) (hd 5)
  exact ⟨t1, tauB_two_eq_zero hA h0 (hd 1) (hd 2),
    block_decomp (by decide) (by decide) (by decide) (hA 1) (hA 2) (hA 3) t1⟩

/-- **Theorem 13 (1)** of the jet tower: no nonzero multiaffine polynomial vanishes to order
three along the level subspace. -/
theorem eq_zero_of_mem_levelIdeal_pow_three {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h : R ∈ levelIdeal (K := K) ^ 3) : R = 0 := by
  have hA : ∀ v, Aff v R := fun v => aff_of_degreeOf_le (hR v)
  obtain ⟨-, -, hdec⟩ := level_decomp hR (Ideal.pow_le_pow_right (by norm_num) h)
  -- `tauB 1 2 3 (∂ₖ R) = 0` for `k = 1, 2`
  have hk : ∀ k, tauB 1 2 3 (pderiv k R) = 0 := by
    intro k
    have hk2 : pderiv k R ∈ levelIdeal (K := K) ^ 2 := pderiv_mem_pow k 2 R h
    have hk1 : ∀ l, pderiv l (pderiv k R) ∈ levelIdeal (K := K) := fun l => by
      simpa using pderiv_mem_pow l 1 _ hk2
    exact tauB_one_eq_zero (fun v => aff_pderiv k (hA v))
      (tauB_tauB_eq_zero_of_mem (Ideal.pow_le_self two_ne_zero hk2))
      (tauB_tauB_eq_zero_of_mem (hk1 4)) (tauB_tauB_eq_zero_of_mem (hk1 5))
  have a1 : (1 : Fin 8) ∉ (cA 1 2 3 R).vars := cA_i (by decide) (hA 1)
  have a3 : (3 : Fin 8) ∉ (cA 1 2 3 R).vars := cA_c (by decide) (by decide) (hA 3)
  have a2 := cA_aff_j (c := (3 : Fin 8)) (show (1 : Fin 8) ≠ 2 by decide) (hA 2)
  have b2 : (2 : Fin 8) ∉ (cB 1 2 3 R).vars := cB_j (by decide) (hA 2)
  have b3 : (3 : Fin 8) ∉ (cB 1 2 3 R).vars := cB_c (by decide) (by decide) (hA 3)
  have b1 := cB_aff_i (j := (2 : Fin 8)) (c := (3 : Fin 8)) (hA 1)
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

/-! ### The normal form of `W₂` -/

/-- `Δ₁ = X₁ − X₃`, `Δ₂ = X₂ − X₃`. -/
def dl : Fin 2 → MvPolynomial (Fin 8) K := ![X 1 - X 3, X 2 - X 3]

/-- `Δ′₁ = X₄ − X₆`, `Δ′₂ = X₅ − X₆`. -/
def dl' : Fin 2 → MvPolynomial (Fin 8) K := ![X 4 - X 6, X 5 - X 6]

/-- The slot `ā` (`1̄ = 2`, `2̄ = 1`). -/
def barSlot : Fin 2 → Fin 8 := ![2, 1]

/-- The slot `b̄′` (`1̄′ = 5`, `2̄′ = 4`). -/
def barSlot' : Fin 2 → Fin 8 := ![5, 4]

/-- The level arguments `(X₀, X_ā, X′_b̄, X₇)` of `F_{ab}`. -/
def levelArgs (a b : Fin 2) : Fin 4 → Fin 8 := ![0, barSlot a, barSlot' b, 7]

/-- The normal form `Σ_{a,b} Δ_a Δ′_b F_{ab}(X₀, X_ā, X′_b̄, X₇)` (Theorem 13 (2)). -/
def w2Poly (F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) : MvPolynomial (Fin 8) K :=
  ∑ a, ∑ b, dl a * dl' b * rename (levelArgs a b) (F a b)

/-- Every normal form lies in `levelIdeal ^ 2`. -/
theorem w2Poly_mem (F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) :
    w2Poly F ∈ levelIdeal (K := K) ^ 2 := by
  unfold w2Poly
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  rw [pow_two]
  refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ?_ ?_)
  · fin_cases a <;> exact Ideal.subset_span (by simp [dl])
  · fin_cases b <;> exact Ideal.subset_span (by simp [dl'])

theorem exists_coef {G : MvPolynomial (Fin 8) K} {f : Fin 4 → Fin 8} (hf : Injective f)
    (hfree : ∀ v, (∀ t, f t ≠ v) → v ∉ G.vars) (haff : ∀ t, Aff (f t) G) :
    ∃ F : MvPolynomial (Fin 4) K, rename f F = G ∧ ∀ t, F.degreeOf t ≤ 1 := by
  obtain ⟨F, hF⟩ := exists_rename_eq_of_vars_subset_range G f hf (fun v hv => by
    by_contra h
    exact hfree v (fun t ht => h ⟨t, ht⟩) (Finset.mem_coe.mp hv))
  refine ⟨F, hF, fun t => ?_⟩
  rw [← degreeOf_rename_of_injective hf t, hF]
  exact (haff t).degreeOf_le

/-- **Theorem 13 (2)** of the jet tower: every multiaffine polynomial vanishing to order two
along the level subspace has the normal form `w2Poly F` with multiaffine `F_{ab}`. -/
theorem exists_w2Poly_of_mem {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h : R ∈ levelIdeal (K := K) ^ 2) :
    ∃ F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K, (∀ a b v, (F a b).degreeOf v ≤ 1) ∧
      R = w2Poly F := by
  have hA : ∀ v, Aff v R := fun v => aff_of_degreeOf_le (hR v)
  obtain ⟨-, t2, hdec⟩ := level_decomp hR h
  -- the two first-block coefficients
  have tα : tauB 4 5 6 (cA 1 2 3 R) = 0 := by
    rw [tauB_two_cA, t2]; simp [cA, d00, d11]
  have tβ : tauB 4 5 6 (cB 1 2 3 R) = 0 := by
    rw [tauB_two_cB, t2]; simp [cB, d10, d01]
  have αA : ∀ v : Fin 8, v ≠ 1 → v ≠ 2 → v ≠ 3 → Aff v (cA 1 2 3 R) := fun v h1 h2 h3 =>
    cA_aff h1.symm h2.symm h3.symm (hA v)
  have βA : ∀ v : Fin 8, v ≠ 1 → v ≠ 2 → v ≠ 3 → Aff v (cB 1 2 3 R) := fun v h1 h2 h3 =>
    cB_aff h1.symm h2.symm h3.symm (hA v)
  have α4 := αA 4 (by decide) (by decide) (by decide)
  have α5 := αA 5 (by decide) (by decide) (by decide)
  have α6 := αA 6 (by decide) (by decide) (by decide)
  have β4 := βA 4 (by decide) (by decide) (by decide)
  have β5 := βA 5 (by decide) (by decide) (by decide)
  have β6 := βA 6 (by decide) (by decide) (by decide)
  have hα := block_decomp (by decide) (by decide) (by decide) α4 α5 α6 tα
  have hβ := block_decomp (by decide) (by decide) (by decide) β4 β5 β6 tβ
  have α1 : (1 : Fin 8) ∉ (cA 1 2 3 R).vars := cA_i (by decide) (hA 1)
  have α3 : (3 : Fin 8) ∉ (cA 1 2 3 R).vars := cA_c (by decide) (by decide) (hA 3)
  have α2 := cA_aff_j (c := (3 : Fin 8)) (show (1 : Fin 8) ≠ 2 by decide) (hA 2)
  have β2 : (2 : Fin 8) ∉ (cB 1 2 3 R).vars := cB_j (by decide) (hA 2)
  have β3 : (3 : Fin 8) ∉ (cB 1 2 3 R).vars := cB_c (by decide) (by decide) (hA 3)
  have β1 := cB_aff_i (j := (2 : Fin 8)) (c := (3 : Fin 8)) (hA 1)
  have α0 := αA 0 (by decide) (by decide) (by decide)
  have α7 := αA 7 (by decide) (by decide) (by decide)
  have β0 := βA 0 (by decide) (by decide) (by decide)
  have β7 := βA 7 (by decide) (by decide) (by decide)
  -- the four coefficients
  obtain ⟨F00, e00, d00'⟩ := exists_coef (G := cA 4 5 6 (cA 1 2 3 R)) (f := levelArgs 0 0)
    (by decide) (fun v hv => by
      fin_cases v
      · exact (hv 0 rfl).elim
      · exact cA_free (show (5 : Fin 8) ≠ 1 by decide) α1
      · exact (hv 1 rfl).elim
      · exact cA_free (show (5 : Fin 8) ≠ 3 by decide) α3
      · exact cA_i (by decide) α4
      · exact (hv 2 rfl).elim
      · exact cA_c (by decide) (by decide) α6
      · exact (hv 3 rfl).elim)
    (fun t => by
      fin_cases t
      · exact cA_aff (by decide) (by decide) (by decide) α0
      · exact cA_aff (by decide) (by decide) (by decide) α2
      · exact cA_aff_j (by decide) α5
      · exact cA_aff (by decide) (by decide) (by decide) α7)
  obtain ⟨F01, e01, d01'⟩ := exists_coef (G := cB 4 5 6 (cA 1 2 3 R)) (f := levelArgs 0 1)
    (by decide) (fun v hv => by
      fin_cases v
      · exact (hv 0 rfl).elim
      · exact cB_free (show (4 : Fin 8) ≠ 1 by decide) α1
      · exact (hv 1 rfl).elim
      · exact cB_free (show (4 : Fin 8) ≠ 3 by decide) α3
      · exact (hv 2 rfl).elim
      · exact cB_j (by decide) α5
      · exact cB_c (by decide) (by decide) α6
      · exact (hv 3 rfl).elim)
    (fun t => by
      fin_cases t
      · exact cB_aff (by decide) (by decide) (by decide) α0
      · exact cB_aff (by decide) (by decide) (by decide) α2
      · exact cB_aff_i α4
      · exact cB_aff (by decide) (by decide) (by decide) α7)
  obtain ⟨F10, e10, d10'⟩ := exists_coef (G := cA 4 5 6 (cB 1 2 3 R)) (f := levelArgs 1 0)
    (by decide) (fun v hv => by
      fin_cases v
      · exact (hv 0 rfl).elim
      · exact (hv 1 rfl).elim
      · exact cA_free (show (5 : Fin 8) ≠ 2 by decide) β2
      · exact cA_free (show (5 : Fin 8) ≠ 3 by decide) β3
      · exact cA_i (by decide) β4
      · exact (hv 2 rfl).elim
      · exact cA_c (by decide) (by decide) β6
      · exact (hv 3 rfl).elim)
    (fun t => by
      fin_cases t
      · exact cA_aff (by decide) (by decide) (by decide) β0
      · exact cA_aff (by decide) (by decide) (by decide) β1
      · exact cA_aff_j (by decide) β5
      · exact cA_aff (by decide) (by decide) (by decide) β7)
  obtain ⟨F11, e11, d11'⟩ := exists_coef (G := cB 4 5 6 (cB 1 2 3 R)) (f := levelArgs 1 1)
    (by decide) (fun v hv => by
      fin_cases v
      · exact (hv 0 rfl).elim
      · exact (hv 1 rfl).elim
      · exact cB_free (show (4 : Fin 8) ≠ 2 by decide) β2
      · exact cB_free (show (4 : Fin 8) ≠ 3 by decide) β3
      · exact (hv 2 rfl).elim
      · exact cB_j (by decide) β5
      · exact cB_c (by decide) (by decide) β6
      · exact (hv 3 rfl).elim)
    (fun t => by
      fin_cases t
      · exact cB_aff (by decide) (by decide) (by decide) β0
      · exact cB_aff (by decide) (by decide) (by decide) β1
      · exact cB_aff_i β4
      · exact cB_aff (by decide) (by decide) (by decide) β7)
  refine ⟨![![F00, F01], ![F10, F11]], fun a b v => ?_, ?_⟩
  · fin_cases a <;> fin_cases b
    · exact d00' v
    · exact d01' v
    · exact d10' v
    · exact d11' v
  · have hw : w2Poly ![![F00, F01], ![F10, F11]] =
        dl 0 * dl' 0 * rename (levelArgs 0 0) F00 + dl 0 * dl' 1 * rename (levelArgs 0 1) F01 +
        (dl 1 * dl' 0 * rename (levelArgs 1 0) F10 + dl 1 * dl' 1 * rename (levelArgs 1 1) F11) := by
      simp [w2Poly, Fin.sum_univ_two]
    rw [hw, e00, e01, e10, e11]
    simp only [dl, dl', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hdec + (X 1 - X 3) * hα + (X 2 - X 3) * hβ

end Theorem13

end

end IntegrableSystems.CubeType.O2LevelIdeal
