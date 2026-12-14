module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Theorem 55.1: restriction to a hyperplane and linear forms (O2F-75, infrastructure)

Jet tower `docs/conjectures/o2-jet-tower.md` §55. The proof of Theorem 55.1 restricts rational
functions to the generic point of a hyperplane `H = {p = 0}` and compares poles. Here the
restriction is given by a ring endomorphism `ρ` of the domain `R` whose kernel is `(p)`
(`Kills ρ p`); `Res ρ x r` says that `x ∈ Frac R` is `a/b` with `ρ b ≠ 0` and `r = ρ a / ρ b`.

* `Res` is closed under `+`, `-`, `*`, `/` (nonzero restriction) and is single-valued
  (`Res.unique`); `Res.transfer` moves a restriction between two maps with the same kernel.
* `Res.pole`: if `ρ L = 0`, `ρ S ≠ 0`, `W` is regular and `k·S/L + W` is regular, the restriction
  of `k` is `0` (the pole lemma).
* `Res.step1_ne`, `Res.step1_zero`: the two cases of Step 1 of Theorem 55.1 in cleared form.
* Linear forms `lf a = Σ aᵢ Xᵢ` on `K[X₀..X₁₀]`, the substitution `elim a i` that solves
  `lf a = 0` for `Xᵢ` (`kills_elim`: its kernel is `(lf a)`), and `eq_smul_of_dvd`: a linear form
  divisible by `lf a` is a multiple of `a`.

Not claimed: Theorem 55.1 itself.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1.T55

open MvPolynomial

noncomputable section

section Restriction

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]

local notation "⟪" r "⟫" => algebraMap R F r

/-- `x` is regular at the generic point of `ker ρ`, with restriction `r`. -/
def Res (ρ : R →+* R) (x r : F) : Prop :=
  ∃ a b : R, ρ b ≠ 0 ∧ x * ⟪b⟫ = ⟪a⟫ ∧ r * ⟪ρ b⟫ = ⟪ρ a⟫

/-- The kernel of `ρ` is `(p)`. -/
def Kills (ρ : R →+* R) (p : R) : Prop := ∀ f, ρ f = 0 ↔ p ∣ f

variable {ρ : R →+* R}

theorem alg_ne_zero {b : R} (hb : b ≠ 0) : ⟪b⟫ ≠ 0 := fun h ↦
  hb (IsFractionRing.injective R F (by rw [h, map_zero]))

theorem Res.alg (ρ : R →+* R) (a : R) : Res ρ ⟪a⟫ ⟪ρ a⟫ := by
  refine ⟨a, 1, ?_, ?_, ?_⟩ <;> simp

theorem Res.zero (ρ : R →+* R) : Res ρ (0 : F) 0 := by
  simpa using Res.alg (F := F) ρ 0

theorem Res.add {x y r s : F} (hx : Res ρ x r) (hy : Res ρ y s) : Res ρ (x + y) (r + s) := by
  obtain ⟨a, b, hb, h1, h2⟩ := hx
  obtain ⟨a', b', hb', h1', h2'⟩ := hy
  refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [map_add, map_mul, ← h1, ← h1']; ring
  · simp only [map_add, map_mul, ← h2, ← h2']; ring

theorem Res.neg {x r : F} (hx : Res ρ x r) : Res ρ (-x) (-r) := by
  obtain ⟨a, b, hb, h1, h2⟩ := hx
  exact ⟨-a, b, hb, by rw [map_neg, ← h1]; ring, by rw [map_neg, map_neg, ← h2]; ring⟩

theorem Res.sub {x y r s : F} (hx : Res ρ x r) (hy : Res ρ y s) : Res ρ (x - y) (r - s) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

theorem Res.mul {x y r s : F} (hx : Res ρ x r) (hy : Res ρ y s) : Res ρ (x * y) (r * s) := by
  obtain ⟨a, b, hb, h1, h2⟩ := hx
  obtain ⟨a', b', hb', h1', h2'⟩ := hy
  refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
  · simp only [map_mul, ← h1, ← h1']; ring
  · simp only [map_mul, ← h2, ← h2']; ring

theorem Res.unique {x r s : F} (hr : Res ρ x r) (hs : Res ρ x s) : r = s := by
  obtain ⟨a, b, hb, h1, h2⟩ := hr
  obtain ⟨a', b', hb', h1', h2'⟩ := hs
  have e : a * b' = a' * b := IsFractionRing.injective R F (by
    simp only [map_mul, ← h1, ← h1']; ring)
  have e' : ⟪ρ a⟫ * ⟪ρ b'⟫ = ⟪ρ a'⟫ * ⟪ρ b⟫ := by rw [← map_mul, ← map_mul, ← map_mul, e, map_mul]
  have hb0 : ⟪ρ b⟫ ≠ 0 := alg_ne_zero hb
  have hb0' : ⟪ρ b'⟫ ≠ 0 := alg_ne_zero hb'
  have : r * (⟪ρ b⟫ * ⟪ρ b'⟫) = s * (⟪ρ b⟫ * ⟪ρ b'⟫) := by
    rw [← mul_assoc, h2, mul_comm (⟪ρ b⟫), ← mul_assoc, h2', e']
  exact mul_right_cancel₀ (mul_ne_zero hb0 hb0') this

theorem Res.div {x y r s : F} (hx : Res ρ x r) (hy : Res ρ y s) (hs : s ≠ 0) :
    Res ρ (x / y) (r / s) := by
  obtain ⟨a, b, hb, h1, h2⟩ := hx
  obtain ⟨a', b', hb', h1', h2'⟩ := hy
  have hb0 : ⟪b⟫ ≠ 0 := alg_ne_zero (fun h ↦ hb (by rw [h, map_zero]))
  have hb0' : ⟪b'⟫ ≠ 0 := alg_ne_zero (fun h ↦ hb' (by rw [h, map_zero]))
  have hρb : ⟪ρ b⟫ ≠ 0 := alg_ne_zero hb
  have hρb' : ⟪ρ b'⟫ ≠ 0 := alg_ne_zero hb'
  have ha' : ρ a' ≠ 0 := by
    intro h; apply hs
    have : s * ⟪ρ b'⟫ = 0 := by rw [h2', h, map_zero]
    exact (mul_eq_zero.mp this).resolve_right hρb'
  have hy0 : y ≠ 0 := by
    intro h; apply ha'
    have : a' = 0 := IsFractionRing.injective R F (by rw [← h1', h, zero_mul, map_zero])
    rw [this, map_zero]
  refine ⟨a * b', b * a', by rw [map_mul]; exact mul_ne_zero hb ha', ?_, ?_⟩
  · have hx' : x = ⟪a⟫ / ⟪b⟫ := by rw [← h1]; field_simp
    have hy' : y = ⟪a'⟫ / ⟪b'⟫ := by rw [← h1']; field_simp
    have ha'0 : ⟪a'⟫ ≠ 0 := by rw [← h1']; exact mul_ne_zero hy0 hb0'
    rw [hx', hy', map_mul, map_mul]; field_simp
  · have hr' : r = ⟪ρ a⟫ / ⟪ρ b⟫ := by rw [← h2]; field_simp
    have hs' : s = ⟪ρ a'⟫ / ⟪ρ b'⟫ := by rw [← h2']; field_simp
    have ha'0 : ⟪ρ a'⟫ ≠ 0 := alg_ne_zero ha'
    rw [hr', hs', map_mul, map_mul, map_mul, map_mul]; field_simp

theorem Res.congr {x y r s : F} (h : Res ρ x r) (hx : x = y) (hr : r = s) : Res ρ y s :=
  hx ▸ hr ▸ h

theorem Res.sum {ι : Type*} (t : Finset ι) {f g : ι → F} (h : ∀ i ∈ t, Res ρ (f i) (g i)) :
    Res ρ (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Res.zero (F := F) ρ
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Restrictions move between two maps with the same kernel, and stay zero or nonzero. -/
theorem Res.transfer {ρ' : R →+* R} {p : R} (hρ : Kills ρ p) (hρ' : Kills ρ' p) {x r : F}
    (h : Res ρ x r) : ∃ r', Res ρ' x r' ∧ (r = 0 ↔ r' = 0) := by
  obtain ⟨a, b, hb, h1, h2⟩ := h
  have hb' : ρ' b ≠ 0 := fun h0 ↦ hb ((hρ b).mpr ((hρ' b).mp h0))
  refine ⟨⟪ρ' a⟫ / ⟪ρ' b⟫, ⟨a, b, hb', h1, by field_simp [alg_ne_zero (F := F) hb']⟩, ?_⟩
  have hρb : ⟪ρ b⟫ ≠ 0 := alg_ne_zero hb
  have hρb' : ⟪ρ' b⟫ ≠ 0 := alg_ne_zero hb'
  constructor
  · intro hr
    rw [hr, zero_mul] at h2
    have : ρ a = 0 := IsFractionRing.injective R F (by rw [← h2, map_zero])
    rw [(hρ' a).mpr ((hρ a).mp this), map_zero, zero_div]
  · intro hr
    rw [div_eq_zero_iff] at hr
    have : ρ' a = 0 := IsFractionRing.injective R F (by rw [hr.resolve_right hρb', map_zero])
    have : ρ a = 0 := (hρ a).mpr ((hρ' a).mp this)
    rw [this, map_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_right hρb

theorem Res.transfer_zero {ρ' : R →+* R} {p : R} (hρ : Kills ρ p) (hρ' : Kills ρ' p) {x : F}
    (h : Res ρ x 0) : Res ρ' x 0 := by
  obtain ⟨r', h', hr⟩ := h.transfer hρ hρ'
  rwa [hr.mp rfl] at h'

/-- `S / L` with `ρ L ≠ 0` is regular. -/
theorem Res.frac (ρ : R →+* R) (S L : R) (hL : ρ L ≠ 0) :
    Res ρ (⟪S⟫ / ⟪L⟫) (⟪ρ S⟫ / ⟪ρ L⟫) :=
  (Res.alg ρ S).div (Res.alg ρ L) (alg_ne_zero hL)

/-- **The pole lemma**: with `ρ L = 0` and `ρ S ≠ 0`, if `k·(S/L) + W` and `W` are regular, the
restriction of `k` vanishes. -/
theorem Res.pole {S L : R} (hL : L ≠ 0) (hρL : ρ L = 0) (hρS : ρ S ≠ 0) {k W kb w t : F}
    (hk : Res ρ k kb) (hW : Res ρ W w) (h : Res ρ (k * (⟪S⟫ / ⟪L⟫) + W) t) : kb = 0 := by
  have hL0 : ⟪L⟫ ≠ 0 := alg_ne_zero hL
  have e : k * ⟪S⟫ = (k * (⟪S⟫ / ⟪L⟫) + W) * ⟪L⟫ - W * ⟪L⟫ := by field_simp; ring
  have h1 : Res ρ (k * ⟪S⟫) (kb * ⟪ρ S⟫) := hk.mul (Res.alg ρ S)
  have h2 : Res ρ (k * ⟪S⟫) (t * ⟪ρ L⟫ - w * ⟪ρ L⟫) :=
    e ▸ (h.mul (Res.alg ρ L)).sub (hW.mul (Res.alg ρ L))
  have := h1.unique h2
  rw [hρL, map_zero, mul_zero, mul_zero, sub_zero] at this
  exact (mul_eq_zero.mp this).resolve_right (alg_ne_zero hρS)

/-- **Step 1 of Theorem 55.1, `λ′_s ≠ 0`**: if `(τn + m)(λτ + δ″) = (τn″ + m″)(λτ + δ)` with
`τ = S/L` a pole along `ker ρ`, then `n` and `n″` have the same restriction. -/
theorem Res.step1_ne {S L : R} (hL : L ≠ 0) (hρL : ρ L = 0) (hρS : ρ S ≠ 0)
    {n n₂ m m₂ δ δ₂ lam r r₂ mb mb₂ db db₂ lb : F} (hn : Res ρ n r) (hn₂ : Res ρ n₂ r₂)
    (hm : Res ρ m mb) (hm₂ : Res ρ m₂ mb₂) (hδ : Res ρ δ db) (hδ₂ : Res ρ δ₂ db₂)
    (hlam : Res ρ lam lb) (hlb : lb ≠ 0)
    (h : (⟪S⟫ / ⟪L⟫ * n + m) * (lam * (⟪S⟫ / ⟪L⟫) + δ₂) =
      (⟪S⟫ / ⟪L⟫ * n₂ + m₂) * (lam * (⟪S⟫ / ⟪L⟫) + δ)) : r = r₂ := by
  have hL0 : ⟪L⟫ ≠ 0 := alg_ne_zero hL
  have h' : (⟪S⟫ * n + ⟪L⟫ * m) * (lam * ⟪S⟫ + ⟪L⟫ * δ₂) =
      (⟪S⟫ * n₂ + ⟪L⟫ * m₂) * (lam * ⟪S⟫ + ⟪L⟫ * δ) := by
    have e1 : (⟪S⟫ * n + ⟪L⟫ * m) * (lam * ⟪S⟫ + ⟪L⟫ * δ₂) =
        (⟪S⟫ / ⟪L⟫ * n + m) * (lam * (⟪S⟫ / ⟪L⟫) + δ₂) * ⟪L⟫ ^ 2 := by field_simp
    have e2 : (⟪S⟫ * n₂ + ⟪L⟫ * m₂) * (lam * ⟪S⟫ + ⟪L⟫ * δ) =
        (⟪S⟫ / ⟪L⟫ * n₂ + m₂) * (lam * (⟪S⟫ / ⟪L⟫) + δ) * ⟪L⟫ ^ 2 := by field_simp
    rw [e1, e2, h]
  have A := (((Res.alg ρ S).mul hn).add ((Res.alg ρ L).mul hm)).mul
    ((hlam.mul (Res.alg ρ S)).add ((Res.alg ρ L).mul hδ₂))
  have B := (((Res.alg ρ S).mul hn₂).add ((Res.alg ρ L).mul hm₂)).mul
    ((hlam.mul (Res.alg ρ S)).add ((Res.alg ρ L).mul hδ))
  rw [h'] at A
  have := A.unique B
  rw [hρL, map_zero] at this
  have hS0 : ⟪ρ S⟫ ≠ 0 := alg_ne_zero hρS
  have : (r - r₂) * (lb * ⟪ρ S⟫ ^ 2) = 0 := by linear_combination this
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by positivity))

/-- **Step 1 of Theorem 55.1, `λ′_s = 0`**: if `(τn + m)·D = N·δ` with `D` restricting to a
nonzero value, `N`, `δ`, `m` regular and `τ = S/L` a pole, then `n` restricts to `0`. -/
theorem Res.step1_zero {S L : R} (hL : L ≠ 0) (hρL : ρ L = 0) (hρS : ρ S ≠ 0)
    {n m D N δ r mb d nb db : F} (hn : Res ρ n r) (hm : Res ρ m mb) (hD : Res ρ D d) (hd : d ≠ 0)
    (hN : Res ρ N nb) (hδ : Res ρ δ db) (h : (⟪S⟫ / ⟪L⟫ * n + m) * D = N * δ) : r = 0 := by
  have hL0 : ⟪L⟫ ≠ 0 := alg_ne_zero hL
  have h' : (⟪S⟫ * n + ⟪L⟫ * m) * D = ⟪L⟫ * (N * δ) := by
    rw [← h]; field_simp
  have A := (((Res.alg ρ S).mul hn).add ((Res.alg ρ L).mul hm)).mul hD
  have B := (Res.alg ρ L).mul (hN.mul hδ)
  rw [h'] at A
  have := A.unique B
  rw [hρL, map_zero] at this
  have hS0 : ⟪ρ S⟫ ≠ 0 := alg_ne_zero hρS
  have : r * (⟪ρ S⟫ * d) = 0 := by linear_combination this
  exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hS0 hd)

end Restriction

/-! ## Linear forms and the elimination substitution -/

section Linear

variable {K : Type*} [Field K]

/-- The linear form `Σ aᵢ Xᵢ`. -/
def lf (a : Fin 11 → K) : MvPolynomial (Fin 11) K := ∑ i, C (a i) * X i

theorem lf_sub_smul (a b : Fin 11 → K) (t : K) : lf (b - t • a) = lf b - C t * lf a := by
  simp only [lf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

theorem coeff_lf (a : Fin 11 → K) (j : Fin 11) : (lf a).coeff (Finsupp.single j 1) = a j := by
  simp only [lf, coeff_sum, coeff_C_mul, coeff_X']
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [if_neg (fun h ↦ hb (Finsupp.single_left_injective one_ne_zero h)), mul_zero]
  · simp

theorem eq_zero_of_lf {a : Fin 11 → K} (h : lf a = 0) : a = 0 := by
  ext j; rw [← coeff_lf a j, h]; simp

/-- Solve `lf a = 0` for `Xᵢ`. -/
def elim (a : Fin 11 → K) (i : Fin 11) : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
  aeval fun j ↦ if j = i then X i - C (a i)⁻¹ * lf a else X j

theorem elim_X_ne (a : Fin 11 → K) {i j : Fin 11} (h : j ≠ i) : elim a i (X j) = X j := by
  simp [elim, h]

theorem elim_C (a : Fin 11 → K) (i : Fin 11) (k : K) : elim a i (C k) = C k := by
  simp [elim]

theorem elim_lf {a : Fin 11 → K} {i : Fin 11} (b : Fin 11 → K) :
    elim a i (lf b) = lf (b - (b i / a i) • a) := by
  rw [lf_sub_smul]
  simp only [lf, map_sum, map_mul, elim, aeval_C, aeval_X, algebraMap_eq]
  have : ∀ j, C (b j) * (if j = i then X i - C (a i)⁻¹ * ∑ k, C (a k) * X k else X j) =
      C (b j) * X j - if j = i then C (b j) * (C (a i)⁻¹ * ∑ k, C (a k) * X k) else 0 := by
    intro j; split_ifs with h
    · subst h; ring
    · ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [div_eq_mul_inv, map_mul]; ring

theorem elim_lf_self {a : Fin 11 → K} {i : Fin 11} (hi : a i ≠ 0) : elim a i (lf a) = 0 := by
  rw [elim_lf, div_self hi, one_smul, sub_self]
  simp [lf]

/-- **The kernel of `elim a i` is `(lf a)`.** -/
theorem kills_elim {a : Fin 11 → K} {i : Fin 11} (hi : a i ≠ 0) :
    Kills (elim a i).toRingHom (lf a) := by
  intro f
  constructor
  · intro hf
    set q := Ideal.Quotient.mkₐ K (Ideal.span {lf a})
    have hq : q.comp (elim a i) = q := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = i
      · subst hj
        have : q (lf a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
        simp only [AlgHom.comp_apply, elim, aeval_X, if_true, map_sub, map_mul, this, mul_zero,
          sub_zero]
      · simp [elim_X_ne a hj]
    have h1 : q f = q (elim a i f) := by rw [← AlgHom.comp_apply, hq]
    change elim a i f = 0 at hf
    rw [hf, map_zero] at h1
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  · rintro ⟨g, rfl⟩
    change elim a i (lf a * g) = 0
    rw [map_mul, elim_lf_self hi, zero_mul]

/-- A linear form divisible by `lf a` is a multiple of `a`. -/
theorem eq_smul_of_dvd {a b : Fin 11 → K} {i : Fin 11} (hi : a i ≠ 0) (h : lf a ∣ lf b) :
    b = (b i / a i) • a := by
  have := ((kills_elim hi) (lf b)).mpr h
  change elim a i (lf b) = 0 at this
  rw [elim_lf] at this
  exact sub_eq_zero.mp (eq_zero_of_lf this)

end Linear

end

end IntegrableSystems.CubeType.O2ConjS1.T55
