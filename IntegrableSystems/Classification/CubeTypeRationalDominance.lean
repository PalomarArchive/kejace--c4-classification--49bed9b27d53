module

public import IntegrableSystems.Classification.CubeTypeCertificates
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# A rational self-map of affine space with a generic left inverse is dominant

Tool for the corner reversal of generic agreement (`CubeTypeCornerReversal`, fix F1 of
`docs/conjectures/o2-theorem10-referee.md`). Over an infinite field `K`, let `Φ` be a map
`Kⁿ → Kⁿ` whose components are quotients of polynomials on a principal open set `{H ≠ 0}`.

* `IsRatOn U f`: on the set `U`, the function `f` is a quotient of two polynomials with nonzero
  denominator. Closed under sums, products, quotients and substitution into a polynomial
  (`IsRatOn.add`, `IsRatOn.mul`, `IsRatOn.div`, `IsRatOn.eval_comp`).
* `IsRatOn.eq_zero_or_generic`: such a function on `{H ≠ 0}` is zero there, or nonzero on a
  smaller nonempty principal open set.
* `eq_zero_of_generic_left_inverse` (**dominance**): if every coordinate `zᵢ` is recovered from
  `Φ z` as a quotient `Gᵢ(Φ z) / Eᵢ(Φ z)` of polynomials, for every `z` in `{H ≠ 0}`, then a
  polynomial `S` with `S(Φ z) = 0` on `{H ≠ 0}` is zero.

Proof of the dominance statement: the components of `Φ` are elements `φⱼ` of the function field
`K(z)`, and the left inverse gives `zᵢ = Gᵢ(φ) / Eᵢ(φ)`. So `K(z)` is algebraic over `K[φ]`, and
`n` elements over which a field of transcendence degree `n` is algebraic are algebraically
independent. No assumption on the characteristic.

Scope: a general algebraic lemma, not a statement about cube rules.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.RatDominance

open MvPolynomial

variable {K : Type*} [Field K] {σ : Type*}

/-- On the set `U`, the function `f` is a quotient of two polynomials, with nonzero
denominator. -/
def IsRatOn (U : Set (σ → K)) (f : (σ → K) → K) : Prop :=
  ∃ N D : MvPolynomial σ K, ∀ z ∈ U, eval z D ≠ 0 ∧ f z * eval z D = eval z N

namespace IsRatOn

variable {U V : Set (σ → K)} {f g : (σ → K) → K}

theorem mono (h : IsRatOn V f) (hUV : U ⊆ V) : IsRatOn U f := by
  obtain ⟨N, D, h⟩ := h
  exact ⟨N, D, fun z hz ↦ h z (hUV hz)⟩

theorem congr (h : IsRatOn U f) (hfg : ∀ z ∈ U, g z = f z) : IsRatOn U g := by
  obtain ⟨N, D, h⟩ := h
  exact ⟨N, D, fun z hz ↦ ⟨(h z hz).1, by rw [hfg z hz]; exact (h z hz).2⟩⟩

theorem add (hf : IsRatOn U f) (hg : IsRatOn U g) : IsRatOn U fun z ↦ f z + g z := by
  obtain ⟨N, D, h⟩ := hf
  obtain ⟨N', D', h'⟩ := hg
  refine ⟨N * D' + N' * D, D * D', fun z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h z hz
  obtain ⟨h1', h2'⟩ := h' z hz
  refine ⟨by rw [map_mul]; exact mul_ne_zero h1 h1', ?_⟩
  simp only [map_add, map_mul]
  linear_combination eval z D' * h2 + eval z D * h2'

theorem mul (hf : IsRatOn U f) (hg : IsRatOn U g) : IsRatOn U fun z ↦ f z * g z := by
  obtain ⟨N, D, h⟩ := hf
  obtain ⟨N', D', h'⟩ := hg
  refine ⟨N * N', D * D', fun z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h z hz
  obtain ⟨h1', h2'⟩ := h' z hz
  refine ⟨by rw [map_mul]; exact mul_ne_zero h1 h1', ?_⟩
  simp only [map_mul]
  linear_combination g z * eval z D' * h2 + eval z N * h2'

theorem neg (hf : IsRatOn U f) : IsRatOn U fun z ↦ -f z := by
  obtain ⟨N, D, h⟩ := hf
  refine ⟨-N, D, fun z hz ↦ ⟨(h z hz).1, ?_⟩⟩
  rw [map_neg, ← (h z hz).2]
  ring

/-- A quotient with a denominator that does not vanish on `U`. -/
theorem div (hf : IsRatOn U f) (hg : IsRatOn U g) (hg0 : ∀ z ∈ U, g z ≠ 0) :
    IsRatOn U fun z ↦ f z / g z := by
  obtain ⟨N, D, h⟩ := hf
  obtain ⟨N', D', h'⟩ := hg
  refine ⟨N * D', D * N', fun z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h z hz
  obtain ⟨h1', h2'⟩ := h' z hz
  have hN' : eval z N' ≠ 0 := by rw [← h2']; exact mul_ne_zero (hg0 z hz) h1'
  refine ⟨by rw [map_mul]; exact mul_ne_zero h1 hN', ?_⟩
  simp only [map_mul]
  rw [← h2, ← h2']
  field_simp [hg0 z hz]

end IsRatOn

theorem isRatOn_eval (U : Set (σ → K)) (p : MvPolynomial σ K) : IsRatOn U fun z ↦ eval z p :=
  ⟨p, 1, fun z _ ↦ ⟨by simp, by simp⟩⟩

theorem isRatOn_const (U : Set (σ → K)) (c : K) : IsRatOn U fun _ ↦ c :=
  ⟨C c, 1, fun z _ ↦ ⟨by simp, by simp⟩⟩

theorem isRatOn_apply (U : Set (σ → K)) (i : σ) : IsRatOn U fun z ↦ z i :=
  ⟨X i, 1, fun z _ ↦ ⟨by simp, by simp⟩⟩

/-- Substituting quotients of polynomials into a polynomial gives a quotient of polynomials. -/
theorem IsRatOn.eval_comp {ι : Type*} {U : Set (σ → K)} {Φ : (σ → K) → ι → K}
    (hΦ : ∀ j, IsRatOn U fun z ↦ Φ z j) (G : MvPolynomial ι K) :
    IsRatOn U fun z ↦ eval (Φ z) G := by
  induction G using MvPolynomial.induction_on with
  | C c => exact (isRatOn_const U c).congr fun z _ ↦ by simp
  | add p q hp hq => exact (hp.add hq).congr fun z _ ↦ by simp
  | mul_X p j hp => exact (hp.mul (hΦ j)).congr fun z _ ↦ by simp

/-- A quotient of polynomials on `{H ≠ 0}` is zero there, or nonzero on a smaller nonempty
principal open set. -/
theorem IsRatOn.eq_zero_or_generic {H : MvPolynomial σ K} {f : (σ → K) → K}
    (hf : IsRatOn {z | eval z H ≠ 0} f) (hH : H ≠ 0) :
    (∀ z, eval z H ≠ 0 → f z = 0) ∨
      ∃ H' : MvPolynomial σ K, H' ≠ 0 ∧ ∀ z, eval z H' ≠ 0 → eval z H ≠ 0 ∧ f z ≠ 0 := by
  obtain ⟨N, D, h⟩ := hf
  by_cases hN : N = 0
  · left
    intro z hz
    obtain ⟨h1, h2⟩ := h z hz
    rw [hN, map_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_right h1
  · right
    refine ⟨H * N, mul_ne_zero hH hN, fun z hz ↦ ?_⟩
    rw [map_mul] at hz
    have hzH := left_ne_zero_of_mul hz
    refine ⟨hzH, fun h0 ↦ right_ne_zero_of_mul hz ?_⟩
    rw [← (h z hzH).2, h0, zero_mul]

/-! ## Elements of the function field representing functions on `{H ≠ 0}` -/

section FunctionField

variable {H : MvPolynomial σ K}

/-- The element `a` of the function field `K(z)` represents the function `f` on `{H ≠ 0}`:
both are the quotient `N / D` of the same two polynomials. -/
def Rep (H : MvPolynomial σ K) (a : FractionRing (MvPolynomial σ K)) (f : (σ → K) → K) : Prop :=
  ∃ N D : MvPolynomial σ K,
    a * algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) D =
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) N ∧
      ∀ z, eval z H ≠ 0 → eval z D ≠ 0 ∧ f z * eval z D = eval z N

theorem algebraMap_ne_zero {D : MvPolynomial σ K} (hD : D ≠ 0) :
    algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) D ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD

theorem exists_rep [Infinite K] (hH : H ≠ 0) {f : (σ → K) → K} (hf : IsRatOn {z | eval z H ≠ 0} f) :
    ∃ a, Rep H a f := by
  obtain ⟨N, D, h⟩ := hf
  obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero_iff.mpr hH
  have hD : D ≠ 0 := fun h0 ↦ (h z₀ hz₀).1 (by rw [h0, map_zero])
  exact ⟨algebraMap _ _ N / algebraMap _ _ D, N, D, div_mul_cancel₀ _ (algebraMap_ne_zero hD), h⟩

theorem rep_algebraMap (H : MvPolynomial σ K) (p : MvPolynomial σ K) :
    Rep H (algebraMap _ _ p) fun z ↦ eval z p :=
  ⟨p, 1, by simp, fun z _ ↦ ⟨by simp, by simp⟩⟩

namespace Rep

variable {a b : FractionRing (MvPolynomial σ K)} {f g : (σ → K) → K}

theorem congr (h : Rep H a f) (hfg : ∀ z, eval z H ≠ 0 → g z = f z) : Rep H a g := by
  obtain ⟨N, D, e, h⟩ := h
  exact ⟨N, D, e, fun z hz ↦ ⟨(h z hz).1, by rw [hfg z hz]; exact (h z hz).2⟩⟩

theorem add (hf : Rep H a f) (hg : Rep H b g) : Rep H (a + b) fun z ↦ f z + g z := by
  obtain ⟨N, D, e, h⟩ := hf
  obtain ⟨N', D', e', h'⟩ := hg
  refine ⟨N * D' + N' * D, D * D', ?_, fun z hz ↦ ?_⟩
  · simp only [map_add, map_mul]
    linear_combination algebraMap _ _ D' * e + algebraMap _ _ D * e'
  · obtain ⟨h1, h2⟩ := h z hz
    obtain ⟨h1', h2'⟩ := h' z hz
    refine ⟨by rw [map_mul]; exact mul_ne_zero h1 h1', ?_⟩
    simp only [map_add, map_mul]
    linear_combination eval z D' * h2 + eval z D * h2'

theorem mul (hf : Rep H a f) (hg : Rep H b g) : Rep H (a * b) fun z ↦ f z * g z := by
  obtain ⟨N, D, e, h⟩ := hf
  obtain ⟨N', D', e', h'⟩ := hg
  refine ⟨N * N', D * D', ?_, fun z hz ↦ ?_⟩
  · simp only [map_mul]
    linear_combination b * algebraMap _ _ D' * e + algebraMap _ _ N * e'
  · obtain ⟨h1, h2⟩ := h z hz
    obtain ⟨h1', h2'⟩ := h' z hz
    refine ⟨by rw [map_mul]; exact mul_ne_zero h1 h1', ?_⟩
    simp only [map_mul]
    linear_combination g z * eval z D' * h2 + eval z N * h2'

theorem sub (hf : Rep H a f) (hg : Rep H b g) : Rep H (a - b) fun z ↦ f z - g z := by
  have hneg : Rep H (-1 : FractionRing (MvPolynomial σ K)) fun _ ↦ (-1 : K) :=
    ⟨-1, 1, by simp, fun z _ ↦ ⟨by simp, by simp⟩⟩
  have := hf.add (hneg.mul hg)
  rw [show a + -1 * b = a - b by ring] at this
  exact this.congr fun z _ ↦ by ring

/-- An element representing the zero function on `{H ≠ 0}` is zero. -/
theorem eq_zero [Infinite K] (hf : Rep H a f) (hH : H ≠ 0) (h0 : ∀ z, eval z H ≠ 0 → f z = 0) : a = 0 := by
  obtain ⟨N, D, e, h⟩ := hf
  obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero_iff.mpr hH
  have hD : D ≠ 0 := fun h0 ↦ (h z₀ hz₀).1 (by rw [h0, map_zero])
  have hN : N = 0 := eq_zero_of_eval_eq_zero_on_nonzero_locus hH fun z hz ↦ by
    rw [← (h z hz).2, h0 z hz, zero_mul]
  rw [hN, map_zero] at e
  exact (mul_eq_zero.mp e).resolve_right (algebraMap_ne_zero hD)

/-- An element representing a function without zeros on `{H ≠ 0}` is nonzero. -/
theorem ne_zero [Infinite K] (hf : Rep H a f) (hH : H ≠ 0) (h0 : ∀ z, eval z H ≠ 0 → f z ≠ 0) : a ≠ 0 := by
  obtain ⟨N, D, e, h⟩ := hf
  obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero_iff.mpr hH
  rintro rfl
  rw [zero_mul] at e
  have hN : N = 0 := IsFractionRing.injective (MvPolynomial σ K) _ (by rw [← e, map_zero])
  obtain ⟨h1, h2⟩ := h z₀ hz₀
  rw [hN, map_zero] at h2
  exact h0 z₀ hz₀ ((mul_eq_zero.mp h2).resolve_right h1)

/-- Substitution into a polynomial. -/
theorem aeval {ι : Type*} {φ : ι → FractionRing (MvPolynomial σ K)} {Φ : (σ → K) → ι → K}
    (hφ : ∀ j, Rep H (φ j) fun z ↦ Φ z j) (G : MvPolynomial ι K) :
    Rep H (MvPolynomial.aeval φ G) fun z ↦ eval (Φ z) G := by
  induction G using MvPolynomial.induction_on with
  | C c =>
    have := rep_algebraMap H (C c : MvPolynomial σ K)
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (MvPolynomial σ K)]
      at this
    rw [aeval_C]
    exact this.congr fun z _ ↦ by simp
  | add p q hp hq =>
    rw [map_add]
    exact (hp.add hq).congr fun z _ ↦ by simp
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    exact (hp.mul (hφ j)).congr fun z _ ↦ by simp

end Rep

/-- **Dominance from a generic left inverse.** Let `Φ : Kⁿ → Kⁿ` have components that are
quotients of polynomials on `{H ≠ 0}`, `H ≠ 0`, over an infinite field. Suppose every
coordinate is recovered from `Φ z`: `zᵢ · Eᵢ(Φ z) = Gᵢ(Φ z)` with `Eᵢ(Φ z) ≠ 0`, for polynomials
`Gᵢ, Eᵢ` and every `z` in `{H ≠ 0}`. Then a polynomial vanishing on `Φ({H ≠ 0})` is zero. -/
theorem eq_zero_of_generic_left_inverse [Infinite K] [Finite σ] (hH : H ≠ 0) {Φ : (σ → K) → σ → K}
    (hΦ : ∀ j, IsRatOn {z | eval z H ≠ 0} fun z ↦ Φ z j)
    (hinv : ∀ i, ∃ G E : MvPolynomial σ K, ∀ z, eval z H ≠ 0 →
      eval (Φ z) E ≠ 0 ∧ eval (Φ z) G = z i * eval (Φ z) E)
    {S : MvPolynomial σ K} (hS : ∀ z, eval z H ≠ 0 → eval (Φ z) S = 0) : S = 0 := by
  classical
  choose φ hφ using fun j ↦ exists_rep hH (hΦ j)
  have hrep : ∀ G : MvPolynomial σ K, Rep H (MvPolynomial.aeval φ G) fun z ↦ eval (Φ z) G :=
    Rep.aeval hφ
  have hmem : ∀ G : MvPolynomial σ K,
      MvPolynomial.aeval φ G ∈ Algebra.adjoin K (Set.range φ) := fun G ↦ by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨G, rfl⟩
  -- every coordinate function is algebraic over `K[φ]`
  have hX : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range φ))
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X i)) := by
    intro i
    obtain ⟨G, E, hGE⟩ := hinv i
    have hE : MvPolynomial.aeval φ E ≠ 0 := (hrep E).ne_zero hH fun z hz ↦ (hGE z hz).1
    have hG : MvPolynomial.aeval φ G - algebraMap _ _ (X i) * MvPolynomial.aeval φ E = 0 :=
      ((hrep G).sub ((rep_algebraMap H (X i)).mul (hrep E))).eq_zero hH fun z hz ↦ by
        simp [(hGE z hz).2]
    refine ⟨Polynomial.C (⟨_, hmem E⟩ : Algebra.adjoin K (Set.range φ)) * Polynomial.X -
      Polynomial.C ⟨_, hmem G⟩, fun h0 ↦ ?_, ?_⟩
    · have := congrArg (fun p ↦ p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at this
      exact hE (congrArg Subtype.val this)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change MvPolynomial.aeval φ E * _ - MvPolynomial.aeval φ G = 0
      linear_combination -hG
  have hpoly : ∀ p : MvPolynomial σ K, IsAlgebraic (Algebra.adjoin K (Set.range φ))
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (MvPolynomial σ K),
        IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range φ))]
      exact isAlgebraic_algebraMap _
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p j hp => rw [map_mul]; exact hp.mul (hX j)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range φ))
      (FractionRing (MvPolynomial σ K)) := ⟨fun a ↦ by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) a
    rw [div_eq_mul_inv]
    exact (hpoly p).mul (hpoly q).inv⟩
  -- the coordinate functions are algebraically independent, so the transcendence degree is `n`
  have hXind : AlgebraicIndependent K
      (IsScalarTower.toAlgHom K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) ∘ X) :=
    (MvPolynomial.algebraicIndependent_X σ K).map' (IsFractionRing.injective _ _)
  have hbasis : IsTranscendenceBasis K φ :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K φ
      hXind.lift_cardinalMk_le_trdeg
  have hS0 : MvPolynomial.aeval φ S = 0 := (hrep S).eq_zero hH hS
  exact (injective_iff_map_eq_zero _).mp hbasis.1 S hS0

end FunctionField

end IntegrableSystems.CubeType.RatDominance
