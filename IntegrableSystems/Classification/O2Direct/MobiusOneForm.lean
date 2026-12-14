module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import IntegrableSystems.Classification.CubeTypeParityPencil

/-!
# Purely algebraic classification of Möbius-invariant rational 1-forms on `ℙ¹`

Over `[Field K] [IsAlgClosed K] [CharZero K]`, let `ω = (p(t) / q(t)) dt` be a nonzero rational
1-form on `ℙ¹(K) = Option K`. This file proves **without any analysis, logarithms, exponentials,
or ODEs**:

* `mobAct g : Option K → Option K`: action of `GL₂(K)` (`gdet g ≠ 0`) on `ℙ¹(K)`, with
  `mobAct_gmul`, `mobAct_id`, `mobAct_injective`, and 3-point rigidity
  `mobProp_id_of_three_fixed`.
* `mobPullPoly D g f`: homogenized degree-`D` Möbius pullback of `f : Polynomial K`, satisfying
  multiplicativity `mobPullPoly_mul` and functoriality `mobPullPoly_gmul`.
* `ordHom D f x`, `ordOneForm p q x`: divisor of `ω = (p/q) dt` on `ℙ¹(K)` with exact pullback
  invariance `ordHom_mobPullPoly`.
* **`mobius_one_form_dichotomy`**: if `ω = (p/q) dt` (`p, q ≠ 0`) is invariant (`g^* ω = ω`) under
  infinitely many pairwise non-proportional `g ∈ GL₂(K)`, then there exists `β ∈ GL₂(K)` (`gdet β ≠ 0`)
  and `κ ∈ Kˣ` such that either:
  - `β^* ω = κ dy` (`mobPullPoly (M-2) β p * C (gdet β) = C κ * mobPullPoly M β q`), or
  - `β^* ω = (κ / y) dy` (`mobPullPoly (M-2) β p * C (gdet β) * X = C κ * mobPullPoly M β q`).

Shared by `(T0)` (`ZeroFirstOrderType.lean`) and `O2-PAR2` (`ParityRank2Alternating.lean`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset Polynomial Classical
open IntegrableSystems.CubeType.O2ListLevelTwist IntegrableSystems.CubeType.O2ListEdgeQuad
open IntegrableSystems.CubeType.O2MainConditional

noncomputable section

variable {K : Type*} [Field K]

/-! ## Möbius action on `ℙ¹(K) = Option K` -/

private theorem gadj_gmul_eq (g : K × K × K × K) :
    gmul (gadj g) g = (gdet g, (0 : K), (0 : K), gdet g) := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [gmul, gadj, gdet, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Action of `g = (a, b, c, d)` on `ℙ¹(K) = Option K` (`none = ∞`, `some x = x`). -/
def mobAct (g : K × K × K × K) : Option K → Option K
  | none => if g.2.2.1 = 0 then none else some (g.1 / g.2.2.1)
  | some x => if g.2.2.1 * x + g.2.2.2 = 0 then none
      else some ((g.1 * x + g.2.1) / (g.2.2.1 * x + g.2.2.2))

/-- Projective equivalence of two `2 × 2` matrices (`g = k · h` for some `k ≠ 0`). -/
def MobProp (g h : K × K × K × K) : Prop :=
  ∃ k : K, k ≠ 0 ∧ g = (k * h.1, k * h.2.1, k * h.2.2.1, k * h.2.2.2)

theorem mobAct_id (x : Option K) : mobAct ((1, 0, 0, 1) : K × K × K × K) x = x := by
  cases x <;> simp [mobAct]

theorem mobAct_gmul {g h : K × K × K × K} (hg : gdet g ≠ 0) (hh : gdet h ≠ 0) (x : Option K) :
    mobAct (gmul g h) x = mobAct g (mobAct h x) := by
  obtain ⟨a, b, c, d⟩ := g
  obtain ⟨u, v, w, z⟩ := h
  simp only [gdet] at hg hh
  cases x with
  | none =>
    simp only [mobAct, gmul]
    by_cases hw : w = 0
    · subst hw
      have hu : u ≠ 0 := fun h0 ↦ hh (by simp [h0])
      simp only [↓reduceIte, mul_zero, add_zero, mul_eq_zero, hu]
      by_cases hc : c = 0
      · simp [hc]
      · simp only [hc, or_self, ↓reduceIte, Option.some.injEq]
        exact mul_div_mul_right a c hu
    · simp only [hw, ↓reduceIte]
      by_cases hcw : c * u + d * w = 0
      · have h1 : c * (u / w) + d = 0 := by field_simp; linear_combination hcw
        simp [hcw, h1]
      · have h1 : c * (u / w) + d ≠ 0 := fun h0 ↦ hcw (by
          have := congrArg (· * w) h0; field_simp at this; linear_combination this)
        simp only [hcw, h1, ↓reduceIte, Option.some.injEq]
        field_simp
  | some t =>
    simp only [mobAct, gmul]
    by_cases hwt : w * t + z = 0
    · have hnum : u * t + v ≠ 0 := fun h0 ↦ hh (by
        by_cases hw : w = 0
        · rw [hw, zero_mul, zero_add] at hwt; simp [hw, hwt]
        · have ht : t = -z / w := (eq_div_iff hw).mpr (by linear_combination hwt)
          rw [ht] at h0
          have h1 : -(u * z - v * w) = 0 := by
            have := congrArg (· * w) h0; field_simp at this; linear_combination this
          linear_combination -h1)
      have hden : (c * u + d * w) * t + (c * v + d * z) = c * (u * t + v) := by
        linear_combination d * hwt
      have hnumer : (a * u + b * w) * t + (a * v + b * z) = a * (u * t + v) := by
        linear_combination b * hwt
      rw [ite_eq_left hwt]
      simp only [hden, hnumer]
      by_cases hc : c = 0
      · simp [hc]
      · simp only [hc, mul_eq_zero, hnum, or_false, ↓reduceIte, Option.some.injEq]
        exact mul_div_mul_right a c hnum
    · rw [ite_eq_right hwt]
      have hden : (c * u + d * w) * t + (c * v + d * z) =
          (c * ((u * t + v) / (w * t + z)) + d) * (w * t + z) := by field_simp; ring
      have hnumer : (a * u + b * w) * t + (a * v + b * z) =
          (a * ((u * t + v) / (w * t + z)) + b) * (w * t + z) := by field_simp; ring
      simp only [hden, hnumer]
      by_cases h2 : c * ((u * t + v) / (w * t + z)) + d = 0
      · simp [h2]
      · simp only [h2, mul_eq_zero, hwt, or_false, ↓reduceIte, Option.some.injEq]
        exact mul_div_mul_right _ _ hwt

theorem mobAct_smul {k : K} (hk : k ≠ 0) (g : K × K × K × K) (x : Option K) :
    mobAct (k * g.1, k * g.2.1, k * g.2.2.1, k * g.2.2.2) x = mobAct g x := by
  obtain ⟨a, b, c, d⟩ := g
  cases x with
  | none =>
    simp only [mobAct, mul_eq_zero, hk, false_or]
    by_cases hc : c = 0 <;> simp [hc, mul_div_mul_left _ _ hk]
  | some t =>
    simp only [mobAct]
    have h1 : k * c * t + k * d = k * (c * t + d) := by ring
    have h2 : k * a * t + k * b = k * (a * t + b) := by ring
    rw [h1, h2]
    by_cases hcd : c * t + d = 0
    · simp [hcd]
    · simp [hcd, hk, mul_div_mul_left _ _ hk]

theorem mobAct_gadj_left {g : K × K × K × K} (hg : gdet g ≠ 0) (x : Option K) :
    mobAct (gadj g) (mobAct g x) = x := by
  rw [← mobAct_gmul (by rwa [gdet_gadj]) hg, gadj_gmul_eq]
  have e : (gdet g, (0 : K), (0 : K), gdet g) =
      (gdet g * (1, (0 : K), (0 : K), (1 : K)).1, gdet g * (1, (0 : K), (0 : K), (1 : K)).2.1,
       gdet g * (1, (0 : K), (0 : K), (1 : K)).2.2.1, gdet g * (1, (0 : K), (0 : K), (1 : K)).2.2.2) := by
    simp
  rw [e, mobAct_smul hg, mobAct_id]

theorem mobAct_gadj_right {g : K × K × K × K} (hg : gdet g ≠ 0) (x : Option K) :
    mobAct g (mobAct (gadj g) x) = x := by
  rw [← mobAct_gmul hg (by rwa [gdet_gadj]), gmul_gadj]
  have e : (gdet g, (0 : K), (0 : K), gdet g) =
      (gdet g * (1, (0 : K), (0 : K), (1 : K)).1, gdet g * (1, (0 : K), (0 : K), (1 : K)).2.1,
       gdet g * (1, (0 : K), (0 : K), (1 : K)).2.2.1, gdet g * (1, (0 : K), (0 : K), (1 : K)).2.2.2) := by
    simp
  rw [e, mobAct_smul hg, mobAct_id]

theorem mobAct_injective {g : K × K × K × K} (hg : gdet g ≠ 0) : Injective (mobAct g) :=
  LeftInverse.injective (mobAct_gadj_left hg)

/-- **3-point rigidity**: a Möbius map fixing 3 distinct points of `ℙ¹(K)` is proportional to `id`. -/
theorem mobProp_id_of_three_fixed {g : K × K × K × K} (hg : gdet g ≠ 0)
    {x₁ x₂ x₃ : Option K} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hf1 : mobAct g x₁ = x₁) (hf2 : mobAct g x₂ = x₂) (hf3 : mobAct g x₃ = x₃) :
    MobProp g (1, 0, 0, 1) := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [gdet] at hg
  have hfin : ∀ t : K, mobAct (a, b, c, d) (some t) = some t →
      c * t ^ 2 + (d - a) * t - b = 0 := by
    intro t ht
    simp only [mobAct] at ht
    by_cases hden : c * t + d = 0
    · rw [ite_eq_left hden] at ht; exact absurd ht (by simp)
    · rw [ite_eq_right hden] at ht
      have h1 := (div_eq_iff hden).mp (Option.some.inj ht)
      linear_combination -h1
  have hinf : mobAct (a, b, c, d) none = none → c = 0 := by
    intro h; simp only [mobAct] at h
    by_cases hc : c = 0
    · exact hc
    · rw [ite_eq_right hc] at h; exact absurd h (by simp)
  have hquad_zero : ∀ {r s t : K}, r ≠ s → r ≠ t → s ≠ t →
      c * r ^ 2 + (d - a) * r - b = 0 → c * s ^ 2 + (d - a) * s - b = 0 →
      c * t ^ 2 + (d - a) * t - b = 0 → c = 0 ∧ d = a ∧ b = 0 := by
    intro r s t hrs hrt hst hr hs ht
    have h1 : (r - s) * (c * (r + s) + (d - a)) = 0 := by linear_combination hr - hs
    have h2 : (r - t) * (c * (r + t) + (d - a)) = 0 := by linear_combination hr - ht
    have h1' : c * (r + s) + (d - a) = 0 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hrs)
    have h2' : c * (r + t) + (d - a) = 0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hrt)
    have h3 : c * (s - t) = 0 := by linear_combination h1' - h2'
    have hc : c = 0 := (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hst)
    have hda : d = a := by rw [hc] at h1'; linear_combination h1'
    have hb : b = 0 := by rw [hc, hda] at hr; linear_combination -hr
    exact ⟨hc, hda, hb⟩
  have hlin_zero : ∀ {r s : K}, r ≠ s → c = 0 →
      c * r ^ 2 + (d - a) * r - b = 0 → c * s ^ 2 + (d - a) * s - b = 0 →
      c = 0 ∧ d = a ∧ b = 0 := by
    intro r s hrs hc hr hs
    rw [hc] at hr hs
    have h1 : (d - a) * (r - s) = 0 := by linear_combination hr - hs
    have hda : d = a := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hrs))
    have hb : b = 0 := by rw [hda] at hr; linear_combination -hr
    exact ⟨hc, hda, hb⟩
  have hres : c = 0 ∧ d = a ∧ b = 0 := by
    rcases x₁ with _ | r₁ <;> rcases x₂ with _ | r₂ <;> rcases x₃ with _ | r₃
    · exact (h12 rfl).elim
    · exact (h12 rfl).elim
    · exact (h13 rfl).elim
    · exact hlin_zero (fun h ↦ h23 (congrArg some h)) (hinf hf1) (hfin r₂ hf2) (hfin r₃ hf3)
    · exact (h23 rfl).elim
    · exact hlin_zero (fun h ↦ h13 (congrArg some h)) (hinf hf2) (hfin r₁ hf1) (hfin r₃ hf3)
    · exact hlin_zero (fun h ↦ h12 (congrArg some h)) (hinf hf3) (hfin r₁ hf1) (hfin r₂ hf2)
    · exact hquad_zero (fun h ↦ h12 (congrArg some h)) (fun h ↦ h13 (congrArg some h))
        (fun h ↦ h23 (congrArg some h)) (hfin r₁ hf1) (hfin r₂ hf2) (hfin r₃ hf3)
  obtain ⟨hc, hda, hb⟩ := hres
  have ha : a ≠ 0 := fun h0 ↦ hg (by simp [h0, hc, hb])
  refine ⟨a, ha, ?_⟩
  simp [hc, hda, hb]

/-! ## Homogenized Möbius pullback of univariate polynomials -/

/-- Homogenized degree-`D` Möbius pullback of `f : Polynomial K` by `g = (a, b, c, d)`:
`(c X + d)^D · f((a X + b)/(c X + d))` when `f.natDegree ≤ D`. -/
def mobPullPoly (D : ℕ) (g : K × K × K × K) (f : Polynomial K) : Polynomial K :=
  ∑ i ∈ Finset.range (D + 1),
    C (f.coeff i) * (C g.1 * X + C g.2.1) ^ i * (C g.2.2.1 * X + C g.2.2.2) ^ (D - i)

theorem mobPullPoly_zero (D : ℕ) (g : K × K × K × K) : mobPullPoly D g 0 = 0 := by
  simp [mobPullPoly]

theorem mobPullPoly_C (D : ℕ) (g : K × K × K × K) (r : K) :
    mobPullPoly D g (C r) = C r * (C g.2.2.1 * X + C g.2.2.2) ^ D := by
  rw [mobPullPoly, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [Polynomial.coeff_C, hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ D)) h

theorem mobPullPoly_C_mul (D : ℕ) (g : K × K × K × K) (r : K) (f : Polynomial K) :
    mobPullPoly D g (C r * f) = C r * mobPullPoly D g f := by
  simp only [mobPullPoly, coeff_C_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem mobPullPoly_add (D : ℕ) (g : K × K × K × K) (f₁ f₂ : Polynomial K) :
    mobPullPoly D g (f₁ + f₂) = mobPullPoly D g f₁ + mobPullPoly D g f₂ := by
  simp only [mobPullPoly, coeff_add, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem mobPullPoly_X_sub_C (g : K × K × K × K) (r : K) :
    mobPullPoly 1 g (X - C r) = (C g.1 * X + C g.2.1) - C r * (C g.2.2.1 * X + C g.2.2.2) := by
  simp only [mobPullPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    coeff_sub, coeff_X, coeff_C]
  simp only [↓reduceIte, zero_sub, map_neg, pow_zero, mul_one, Nat.sub_zero,
    pow_one, one_ne_zero, sub_zero, map_one, one_mul, Nat.sub_self]
  ring

/-- Evaluation of `mobPullPoly D g f` at `t` when `c t + d ≠ 0`. -/
theorem eval_mobPullPoly {D : ℕ} {f : Polynomial K} (hD : f.natDegree ≤ D)
    (g : K × K × K × K) {t : K} (hden : g.2.2.1 * t + g.2.2.2 ≠ 0) :
    (mobPullPoly D g f).eval t =
      (g.2.2.1 * t + g.2.2.2) ^ D * f.eval ((g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2)) := by
  rw [mobPullPoly, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, div_pow]
  have hp : (g.2.2.1 * t + g.2.2.2) ^ D =
      (g.2.2.1 * t + g.2.2.2) ^ i * (g.2.2.1 * t + g.2.2.2) ^ (D - i) := by
    rw [← pow_add, Nat.add_sub_of_le hiD]
  rw [hp]
  have hpi : (g.2.2.1 * t + g.2.2.2) ^ i ≠ 0 := pow_ne_zero i hden
  calc f.coeff i * (g.1 * t + g.2.1) ^ i * (g.2.2.1 * t + g.2.2.2) ^ (D - i)
      = f.coeff i * ((g.1 * t + g.2.1) ^ i / (g.2.2.1 * t + g.2.2.2) ^ i *
          (g.2.2.1 * t + g.2.2.2) ^ i) * (g.2.2.1 * t + g.2.2.2) ^ (D - i) := by
        rw [div_mul_cancel₀ _ hpi]
    _ = (g.2.2.1 * t + g.2.2.2) ^ i * (g.2.2.1 * t + g.2.2.2) ^ (D - i) *
          (f.coeff i * ((g.1 * t + g.2.1) ^ i / (g.2.2.1 * t + g.2.2.2) ^ i)) := by ring

theorem natDegree_mobPullPoly_le (D : ℕ) (g : K × K × K × K) (f : Polynomial K) :
    (mobPullPoly D g f).natDegree ≤ D := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (C g.1 * X + C g.2.1 : Polynomial K).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have h2 : (C g.2.2.1 * X + C g.2.2.2 : Polynomial K).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have h3 : (C (f.coeff i) * (C g.1 * X + C g.2.1) ^ i *
      (C g.2.2.1 * X + C g.2.2.2) ^ (D - i)).natDegree ≤
      (C (f.coeff i) * (C g.1 * X + C g.2.1) ^ i).natDegree +
        ((C g.2.2.1 * X + C g.2.2.2) ^ (D - i)).natDegree := natDegree_mul_le
  have h4 : (C (f.coeff i) * (C g.1 * X + C g.2.1) ^ i).natDegree ≤ i :=
    (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ((Nat.mul_le_mul_left i h1).trans (by simp)))
  have h5 : ((C g.2.2.1 * X + C g.2.2.2) ^ (D - i)).natDegree ≤ D - i :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left (D - i) h2).trans (by simp))
  omega

private theorem den_poly_ne_zero {g : K × K × K × K} (hg : gdet g ≠ 0) :
    (C g.2.2.1 * X + C g.2.2.2 : Polynomial K) ≠ 0 := by
  intro h0
  have h00 := congrArg (Polynomial.eval 0) h0
  have h01 := congrArg (Polynomial.eval 1) h0
  simp at h00 h01
  exact hg (by simp [gdet, h00, show g.2.2.1 = 0 by linear_combination h01 - h00])

/-- **Multiplicativity of `mobPullPoly`** (over an infinite field). -/
theorem mobPullPoly_mul [Infinite K] {D₁ D₂ : ℕ} {f₁ f₂ : Polynomial K}
    (h1 : f₁.natDegree ≤ D₁) (h2 : f₂.natDegree ≤ D₂) (g : K × K × K × K) (hg : gdet g ≠ 0) :
    mobPullPoly (D₁ + D₂) g (f₁ * f₂) = mobPullPoly D₁ g f₁ * mobPullPoly D₂ g f₂ := by
  have h12 : (f₁ * f₂).natDegree ≤ D₁ + D₂ := natDegree_mul_le.trans (Nat.add_le_add h1 h2)
  have hden_ne : (C g.2.2.1 * X + C g.2.2.2 : Polynomial K) ≠ 0 := den_poly_ne_zero hg
  apply sub_eq_zero.mp
  by_contra hne
  let bad : Finset K := (mobPullPoly (D₁ + D₂) g (f₁ * f₂) -
    mobPullPoly D₁ g f₁ * mobPullPoly D₂ g f₂).roots.toFinset ∪
    (C g.2.2.1 * X + C g.2.2.2 : Polynomial K).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  have ht1 : (mobPullPoly (D₁ + D₂) g (f₁ * f₂) -
      mobPullPoly D₁ g f₁ * mobPullPoly D₂ g f₂).eval t ≠ 0 := fun h ↦
    ht (mem_union_left _ (Multiset.mem_toFinset.mpr ((mem_roots hne).mpr h)))
  have ht2 : g.2.2.1 * t + g.2.2.2 ≠ 0 := fun h ↦
    ht (mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hden_ne).mpr (by simpa using h))))
  apply ht1
  rw [Polynomial.eval_sub, Polynomial.eval_mul, eval_mobPullPoly h12 g ht2,
    eval_mobPullPoly h1 g ht2, eval_mobPullPoly h2 g ht2, Polynomial.eval_mul, pow_add]
  ring

/-- **Functoriality of `mobPullPoly`**: pulling back by `g` then `h` is pulling back by `gmul g h`. -/
theorem mobPullPoly_gmul [Infinite K] {D : ℕ} {f : Polynomial K} (hD : f.natDegree ≤ D)
    {g h : K × K × K × K} (hg : gdet g ≠ 0) (hh : gdet h ≠ 0) :
    mobPullPoly D h (mobPullPoly D g f) = mobPullPoly D (gmul g h) f := by
  have hDg : (mobPullPoly D g f).natDegree ≤ D := natDegree_mobPullPoly_le D g f
  let d1 : Polynomial K := C h.2.2.1 * X + C h.2.2.2
  let d2 : Polynomial K := C (gmul g h).2.2.1 * X + C (gmul g h).2.2.2
  have hd1 : d1 ≠ 0 := den_poly_ne_zero hh
  have hd2 : d2 ≠ 0 := den_poly_ne_zero (by rw [gdet_gmul]; exact mul_ne_zero hg hh)
  apply sub_eq_zero.mp
  by_contra hne
  let bad : Finset K :=
    (mobPullPoly D h (mobPullPoly D g f) - mobPullPoly D (gmul g h) f).roots.toFinset ∪
    d1.roots.toFinset ∪ d2.roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  have ht0 : (mobPullPoly D h (mobPullPoly D g f) - mobPullPoly D (gmul g h) f).eval t ≠ 0 := fun h0 ↦
    ht (mem_union_left _ (mem_union_left _ (Multiset.mem_toFinset.mpr ((mem_roots hne).mpr h0))))
  have ht1 : h.2.2.1 * t + h.2.2.2 ≠ 0 := fun h0 ↦
    ht (mem_union_left _ (mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hd1).mpr (by simpa [d1] using h0)))))
  have ht2 : (gmul g h).2.2.1 * t + (gmul g h).2.2.2 ≠ 0 := fun h0 ↦
    ht (mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hd2).mpr (by simpa [d2] using h0))))
  have ht3 : g.2.2.1 * ((h.1 * t + h.2.1) / (h.2.2.1 * t + h.2.2.2)) + g.2.2.2 ≠ 0 := by
    intro h0
    apply ht2
    have hmul : (gmul g h).2.2.1 * t + (gmul g h).2.2.2 =
        (g.2.2.1 * ((h.1 * t + h.2.1) / (h.2.2.1 * t + h.2.2.2)) + g.2.2.2) *
          (h.2.2.1 * t + h.2.2.2) := by
      simp only [gmul]; field_simp; ring
    rw [hmul, h0, zero_mul]
  apply ht0
  rw [Polynomial.eval_sub, eval_mobPullPoly hDg h ht1, eval_mobPullPoly hD g ht3,
    eval_mobPullPoly hD (gmul g h) ht2]
  have harg : (g.1 * ((h.1 * t + h.2.1) / (h.2.2.1 * t + h.2.2.2)) + g.2.1) /
      (g.2.2.1 * ((h.1 * t + h.2.1) / (h.2.2.1 * t + h.2.2.2)) + g.2.2.2) =
      ((gmul g h).1 * t + (gmul g h).2.1) / ((gmul g h).2.2.1 * t + (gmul g h).2.2.2) := by
    rw [div_eq_div_iff ht3 ht2]
    have h1 : (g.1 * ((h.1 * t + h.2.1) / (h.2.2.1 * t + h.2.2.2)) + g.2.1) *
        (h.2.2.1 * t + h.2.2.2) = (gmul g h).1 * t + (gmul g h).2.1 := by
      simp only [gmul]; rw [add_mul, mul_assoc, div_mul_cancel₀ _ ht1]; ring
    have h2 : (g.2.2.1 * ((h.1 * t + h.2.1) / (h.2.2.1 * t + h.2.2.2)) + g.2.2.2) *
        (h.2.2.1 * t + h.2.2.2) = (gmul g h).2.2.1 * t + (gmul g h).2.2.2 := by
      simp only [gmul]; rw [add_mul, mul_assoc, div_mul_cancel₀ _ ht1]; ring
    apply mul_right_cancel₀ ht1
    linear_combination ((gmul g h).2.2.1 * t + (gmul g h).2.2.2) * h1 -
      ((gmul g h).1 * t + (gmul g h).2.1) * h2
  have hfac : (h.2.2.1 * t + h.2.2.2) *
      (g.2.2.1 * ((h.1 * t + h.2.1) / (h.2.2.1 * t + h.2.2.2)) + g.2.2.2) =
      (gmul g h).2.2.1 * t + (gmul g h).2.2.2 := by
    simp only [gmul] at ht2 ⊢; field_simp; ring
  rw [harg, ← mul_assoc, ← mul_pow, hfac, sub_self]

theorem mobPullPoly_smul (D : ℕ) (k : K) (g : K × K × K × K) (f : Polynomial K) :
    mobPullPoly D (k * g.1, k * g.2.1, k * g.2.2.1, k * g.2.2.2) f = C (k ^ D) * mobPullPoly D g f := by
  simp only [mobPullPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : C (k * g.1) * X + C (k * g.2.1) = C k * (C g.1 * X + C g.2.1) := by
    simp only [map_mul]; ring
  have h2 : C (k * g.2.2.1) * X + C (k * g.2.2.2) = C k * (C g.2.2.1 * X + C g.2.2.2) := by
    simp only [map_mul]; ring
  rw [h1, h2, mul_pow, mul_pow]
  have hk : C k ^ i * C k ^ (D - i) = C (k ^ D) := by
    rw [← pow_add, Nat.add_sub_of_le hiD, map_pow]
  calc C (f.coeff i) * (C k ^ i * (C g.1 * X + C g.2.1) ^ i) *
        (C k ^ (D - i) * (C g.2.2.1 * X + C g.2.2.2) ^ (D - i))
      = (C k ^ i * C k ^ (D - i)) *
        (C (f.coeff i) * (C g.1 * X + C g.2.1) ^ i * (C g.2.2.1 * X + C g.2.2.2) ^ (D - i)) := by ring
    _ = _ := by rw [hk]

theorem mobPullPoly_id {D : ℕ} {f : Polynomial K} (hD : f.natDegree ≤ D) :
    mobPullPoly D (1, 0, 0, 1) f = f := by
  simp only [mobPullPoly, map_one, map_zero, one_mul, add_zero, zero_mul, zero_add, one_pow, mul_one]
  conv_rhs => rw [Polynomial.as_sum_range' f (D + 1) (Nat.lt_succ_of_le hD)]
  refine Finset.sum_congr rfl fun i _ ↦ Polynomial.C_mul_X_pow_eq_monomial

theorem mobPullPoly_ne_zero [Infinite K] {D : ℕ} {f : Polynomial K} (hf : f ≠ 0)
    (hD : f.natDegree ≤ D) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    mobPullPoly D g f ≠ 0 := by
  intro h0
  have h1 := mobPullPoly_gmul hD hg (by rwa [gdet_gadj])
  rw [h0, mobPullPoly_zero, gmul_gadj] at h1
  have e : (gdet g, (0 : K), (0 : K), gdet g) =
      (gdet g * (1, (0 : K), (0 : K), (1 : K)).1, gdet g * (1, (0 : K), (0 : K), (1 : K)).2.1,
       gdet g * (1, (0 : K), (0 : K), (1 : K)).2.2.1, gdet g * (1, (0 : K), (0 : K), (1 : K)).2.2.2) := by
    simp
  rw [e, mobPullPoly_smul, mobPullPoly_id hD] at h1
  have hc : (C (gdet g ^ D) : Polynomial K) ≠ 0 := C_ne_zero.mpr (pow_ne_zero D hg)
  exact hf ((mul_eq_zero.mp h1.symm).resolve_left hc)

/-! ## Divisors of homogenized polynomials and rational 1-forms on `ℙ¹` -/

/-- Order of vanishing of a degree-`≤ D` polynomial `f` at `x ∈ ℙ¹(K)`. -/
def ordHom (D : ℕ) (f : Polynomial K) : Option K → ℕ
  | some r => f.rootMultiplicity r
  | none => D - f.natDegree

theorem ordHom_C_mul (D : ℕ) {c : K} (hc : c ≠ 0) {f : Polynomial K} (hf : f ≠ 0) (x : Option K) :
    ordHom D (C c * f) x = ordHom D f x := by
  cases x with
  | some r =>
    simp only [ordHom, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hf),
      rootMultiplicity_C, zero_add]
  | none => simp [ordHom, natDegree_C_mul hc]

theorem ordHom_mul {D₁ D₂ : ℕ} {f₁ f₂ : Polynomial K} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (h1 : f₁.natDegree ≤ D₁) (h2 : f₂.natDegree ≤ D₂) (x : Option K) :
    ordHom (D₁ + D₂) (f₁ * f₂) x = ordHom D₁ f₁ x + ordHom D₂ f₂ x := by
  cases x with
  | some r => simp [ordHom, rootMultiplicity_mul (mul_ne_zero hf₁ hf₂)]
  | none => simp only [ordHom, natDegree_mul hf₁ hf₂]; omega

/-- Pullback of a single linear factor `(X - C r)` in degree `1`. -/
private theorem ordHom_mobPullPoly_X_sub_C {g : K × K × K × K} (hg : gdet g ≠ 0) (r : K)
    (x : Option K) :
    ordHom 1 (mobPullPoly 1 g (X - C r)) x = ordHom 1 (X - C r) (mobAct g x) := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [gdet] at hg
  have hlin : mobPullPoly 1 (a, b, c, d) (X - C r) = C (a - r * c) * X + C (b - r * d) := by
    rw [mobPullPoly_X_sub_C]; simp only [map_sub, map_mul]; ring
  have hne : C (a - r * c) * X + C (b - r * d) ≠ 0 := by
    intro h0
    have h00 := congrArg (Polynomial.eval 0) h0
    have h01 := congrArg (Polynomial.eval 1) h0
    simp at h00 h01
    have h1 : a - r * c = 0 := by linear_combination h01 - h00
    have h2 : b - r * d = 0 := h00
    exact hg (by linear_combination d * h1 - c * h2)
  rw [hlin]
  have hrhs : ∀ y : Option K, ordHom 1 (X - C r) y = if y = some r then 1 else 0 := fun y ↦ by
    cases y with
    | none => simp [ordHom]
    | some s =>
      simp only [ordHom, Option.some.injEq, rootMultiplicity_X_sub_C]
  rw [hrhs]
  by_cases har : a - r * c = 0
  · have hc : c ≠ 0 := fun h0 ↦ hg (by rw [h0] at har; simp_all)
    have hbd : b - r * d ≠ 0 := fun h0 ↦ hne (by simp [har, h0])
    have hac : a / c = r := (div_eq_iff hc).mpr (by linear_combination har)
    have hC : C (a - r * c) * X + C (b - r * d) = C (b - r * d) := by simp [har]
    rw [hC]
    cases x with
    | none => simp only [ordHom, natDegree_C, Nat.sub_zero, mobAct, hc, hac, ↓reduceIte]
    | some t =>
      simp only [ordHom, rootMultiplicity_C, mobAct]
      by_cases hden : c * t + d = 0
      · simp [hden]
      · rw [ite_eq_right hden]
        have hne_r : (a * t + b) / (c * t + d) ≠ r := by
          intro heq
          have h1 : a * t + b = r * (c * t + d) := (div_eq_iff hden).mp heq
          exact hbd (by linear_combination h1 - t * har)
        simp [hne_r]
  · set t₀ : K := -(b - r * d) / (a - r * c)
    have hfac : C (a - r * c) * X + C (b - r * d) = C (a - r * c) * (X - C t₀) := by
      simp only [t₀, mul_sub, ← C_mul]
      have : (a - r * c) * (-(b - r * d) / (a - r * c)) = -(b - r * d) := by field_simp
      rw [this, map_neg]; ring
    rw [hfac, ordHom_C_mul 1 har (Polynomial.X_sub_C_ne_zero t₀)]
    cases x with
    | none =>
      simp only [ordHom, natDegree_X_sub_C, Nat.sub_self, mobAct]
      by_cases hc : c = 0
      · simp [hc]
      · rw [ite_eq_right hc]
        have hne_r : a / c ≠ r := fun heq ↦ har (sub_eq_zero.mpr ((div_eq_iff hc).mp heq))
        simp [hne_r]
    | some t =>
      simp only [ordHom, rootMultiplicity_X_sub_C, mobAct]
      by_cases ht : t = t₀
      · subst ht
        have hden : c * t₀ + d ≠ 0 := by
          intro h0
          have h1 : c * (-(b - r * d)) + d * (a - r * c) = 0 := by
            have := congrArg (· * (a - r * c)) h0
            simp only [t₀] at this
            rw [add_mul, mul_assoc, div_mul_cancel₀ _ har] at this
            linear_combination this
          exact hg (by linear_combination h1)
        have hval : (a * t₀ + b) / (c * t₀ + d) = r := by
          rw [div_eq_iff hden]
          have : (a - r * c) * t₀ = -(b - r * d) := by simp only [t₀]; field_simp
          linear_combination this
        simp [hden, hval]
      · simp only [ht, ↓reduceIte]
        by_cases hden : c * t + d = 0
        · simp [hden]
        · rw [ite_eq_right hden]
          have hne_r : (a * t + b) / (c * t + d) ≠ r := by
            intro heq
            have h1 : a * t + b = r * (c * t + d) := (div_eq_iff hden).mp heq
            have h2 : t * (a - r * c) = -(b - r * d) := by linear_combination h1
            exact ht ((eq_div_iff har).mpr h2)
          simp [hne_r]

/-- Pullback of the constant polynomial `1` in degree `1` (`ordHom 1 1` has a single zero at `∞`). -/
private theorem ordHom_mobPullPoly_one {g : K × K × K × K} (hg : gdet g ≠ 0) (x : Option K) :
    ordHom 1 (mobPullPoly 1 g 1) x = ordHom 1 1 (mobAct g x) := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [gdet] at hg
  have h1 : mobPullPoly 1 (a, b, c, d) 1 = C c * X + C d := by
    have := mobPullPoly_C 1 (a, b, c, d) 1
    simpa using this
  rw [h1]
  have hrhs : ∀ y : Option K, ordHom 1 (1 : Polynomial K) y = if y = none then 1 else 0 := fun y ↦ by
    cases y <;> simp [ordHom]
  rw [hrhs]
  by_cases hc : c = 0
  · have hd : d ≠ 0 := fun h0 ↦ hg (by simp [hc, h0])
    rw [hc, map_zero, zero_mul, zero_add]
    cases x with
    | none => simp [ordHom, mobAct]
    | some t => simp [ordHom, mobAct, hd]
  · set t₀ : K := -d / c
    have hfac : C c * X + C d = C c * (X - C t₀) := by
      simp only [t₀, mul_sub, ← C_mul]
      have : c * (-d / c) = -d := by field_simp
      rw [this, map_neg]; ring
    rw [hfac, ordHom_C_mul 1 hc (Polynomial.X_sub_C_ne_zero t₀)]
    cases x with
    | none => simp [ordHom, mobAct, hc]
    | some t =>
      simp only [ordHom, rootMultiplicity_X_sub_C, mobAct]
      by_cases ht : t = t₀
      · subst ht
        have hden : c * t₀ + d = 0 := by simp only [t₀]; field_simp; ring
        simp [hden]
      · have hden : c * t + d ≠ 0 := fun h0 ↦ ht (by
          simp only [t₀]; exact (eq_div_iff hc).mpr (by linear_combination h0))
        simp [ht, hden]

/-- **Divisor invariance under Möbius pullback** (algebraically closed field):
`ordHom D (mobPullPoly D g f) x = ordHom D f (mobAct g x)`. -/
theorem ordHom_mobPullPoly [IsAlgClosed K] {D : ℕ} {f : Polynomial K} (hf : f ≠ 0)
    (hD : f.natDegree ≤ D) {g : K × K × K × K} (hg : gdet g ≠ 0) (x : Option K) :
    ordHom D (mobPullPoly D g f) x = ordHom D f (mobAct g x) := by
  induction D generalizing f with
  | zero =>
    have h0 : f.natDegree = 0 := Nat.le_zero.mp hD
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
    rw [mobPullPoly_C, pow_zero, mul_one]
    cases x <;> cases mobAct g _ <;> simp [ordHom, rootMultiplicity_C, natDegree_C]
  | succ D ih =>
    by_cases hlt : f.natDegree ≤ D
    · have hmul := mobPullPoly_mul (D₁ := D) (D₂ := 1) hlt (by simp : (1 : Polynomial K).natDegree ≤ 1) g hg
      rw [mul_one] at hmul
      rw [hmul, ordHom_mul (mobPullPoly_ne_zero hf hlt hg)
        (mobPullPoly_ne_zero one_ne_zero (by simp) hg)
        (natDegree_mobPullPoly_le D g f) (natDegree_mobPullPoly_le 1 g 1),
        ih hf hlt, ordHom_mobPullPoly_one hg]
      have hr : ordHom (D + 1) f (mobAct g x) = ordHom D f (mobAct g x) + ordHom 1 1 (mobAct g x) := by
        have := ordHom_mul (D₁ := D) (D₂ := 1) hf one_ne_zero hlt (by simp) (mobAct g x)
        rwa [mul_one] at this
      exact hr.symm
    · have hpos : 0 < f.degree := by
        rw [Polynomial.degree_eq_natDegree hf]; exact_mod_cast (by omega : 0 < f.natDegree)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f (ne_of_gt hpos)
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq0 : q ≠ 0 := fun h0 ↦ hf (by rw [hq, h0, mul_zero])
      have hqdeg : q.natDegree ≤ D := by
        have := congrArg Polynomial.natDegree hq
        rw [natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0, natDegree_X_sub_C] at this
        omega
      have hxdeg : (X - C r : Polynomial K).natDegree ≤ 1 := by rw [natDegree_X_sub_C]
      have hmul := mobPullPoly_mul (D₁ := 1) (D₂ := D) hxdeg hqdeg g hg
      rw [Nat.add_comm 1 D] at hmul
      have hord := ordHom_mul (mobPullPoly_ne_zero (Polynomial.X_sub_C_ne_zero r) hxdeg hg)
        (mobPullPoly_ne_zero hq0 hqdeg hg)
        (natDegree_mobPullPoly_le 1 g _) (natDegree_mobPullPoly_le D g q) x
      rw [Nat.add_comm 1 D] at hord
      rw [hq, hmul, hord, ordHom_mobPullPoly_X_sub_C hg r, ih hq0 hqdeg]
      have hr' := ordHom_mul (D₁ := 1) (D₂ := D) (Polynomial.X_sub_C_ne_zero r) hq0
        hxdeg hqdeg (mobAct g x)
      rw [Nat.add_comm 1 D] at hr'
      exact hr'.symm

/-! ## Order and invariance of a rational 1-form `ω = (p/q) dt` -/

/-- Order of the rational 1-form `ω = (p(t) / q(t)) dt` at `x ∈ ℙ¹(K)`. -/
def ordOneForm (p q : Polynomial K) (x : Option K) : ℤ :=
  match x with
  | some r => (p.rootMultiplicity r : ℤ) - (q.rootMultiplicity r : ℤ)
  | none => (q.natDegree : ℤ) - (p.natDegree : ℤ) - 2

/-- The degree bound `M = max (p.natDegree + 2) q.natDegree` for clearing denominators in `g^* ω`. -/
def degBound (p q : Polynomial K) : ℕ := max (p.natDegree + 2) q.natDegree

theorem ordOneForm_eq_ordHom (p q : Polynomial K) (x : Option K) :
    ordOneForm p q x =
      (ordHom (degBound p q - 2) p x : ℤ) - (ordHom (degBound p q) q x : ℤ) := by
  have hp : p.natDegree ≤ degBound p q - 2 := by simp [degBound]; omega
  have hq : q.natDegree ≤ degBound p q := le_max_right _ _
  have h2 : 2 ≤ degBound p q := le_trans (by omega) (le_max_left _ _)
  cases x with
  | some r => simp [ordOneForm, ordHom]
  | none => simp only [ordOneForm, ordHom]; omega

/-- Polynomial form of `g^* (p(t)/q(t) dt) = (p(t)/q(t)) dt`. -/
def OneFormInv (p q : Polynomial K) (g : K × K × K × K) : Prop :=
  mobPullPoly (degBound p q - 2) g p * q * C (gdet g) = mobPullPoly (degBound p q) g q * p

theorem ordOneForm_mobAct_of_inv [IsAlgClosed K] {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (hinv : OneFormInv p q g) (x : Option K) :
    ordOneForm p q (mobAct g x) = ordOneForm p q x := by
  set M := degBound p q
  have hpM : p.natDegree ≤ M - 2 := by simp [M, degBound]; omega
  have hqM : q.natDegree ≤ M := le_max_right _ _
  have hgp : mobPullPoly (M - 2) g p ≠ 0 := mobPullPoly_ne_zero hp hpM hg
  have hgq : mobPullPoly M g q ≠ 0 := mobPullPoly_ne_zero hq hqM hg
  rw [ordOneForm_eq_ordHom, ordOneForm_eq_ordHom, ← ordHom_mobPullPoly hp hpM hg,
    ← ordHom_mobPullPoly hq hqM hg]
  have heq : ordHom ((M - 2) + M) (mobPullPoly (M - 2) g p * q * C (gdet g)) x =
      ordHom (M + (M - 2)) (mobPullPoly M g q * p) x := by
    rw [hinv, Nat.add_comm]
  have hL : ordHom ((M - 2) + M) (mobPullPoly (M - 2) g p * q * C (gdet g)) x =
      ordHom (M - 2) (mobPullPoly (M - 2) g p) x + ordHom M q x := by
    rw [mul_comm _ (C (gdet g)), ordHom_C_mul _ hg (mul_ne_zero hgp hq),
      ordHom_mul hgp hq (natDegree_mobPullPoly_le _ g p) hqM]
  have hR : ordHom (M + (M - 2)) (mobPullPoly M g q * p) x =
      ordHom M (mobPullPoly M g q) x + ordHom (M - 2) p x :=
    ordHom_mul hgq hp (natDegree_mobPullPoly_le _ g q) hpM x
  rw [hL, hR] at heq
  change (ordHom (M - 2) (mobPullPoly (M - 2) g p) x : ℤ) - (ordHom M (mobPullPoly M g q) x : ℤ) =
    (ordHom (M - 2) p x : ℤ) - (ordHom M q x : ℤ)
  omega

/-- Composition of `OneFormInv`. -/
theorem oneFormInv_gmul [Infinite K] {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    {g h : K × K × K × K} (hg : gdet g ≠ 0) (hh : gdet h ≠ 0)
    (h1 : OneFormInv p q g) (h2 : OneFormInv p q h) : OneFormInv p q (gmul g h) := by
  set M := degBound p q
  have hpM : p.natDegree ≤ M - 2 := by simp [M, degBound]; omega
  have hqM : q.natDegree ≤ M := le_max_right _ _
  unfold OneFormInv at h1 h2 ⊢
  have h1' := congrArg (mobPullPoly ((M - 2) + M) h) h1
  rw [mul_comm _ (C (gdet g)), mobPullPoly_C_mul,
    mobPullPoly_mul (natDegree_mobPullPoly_le (M - 2) g p) hqM h hh,
    mobPullPoly_gmul hpM hg hh, Nat.add_comm (M - 2) M,
    mobPullPoly_mul (natDegree_mobPullPoly_le M g q) hpM h hh,
    mobPullPoly_gmul hqM hg hh] at h1'
  have hmp_ne : mobPullPoly (M - 2) h p ≠ 0 := mobPullPoly_ne_zero hp hpM hh
  have hmq_ne : mobPullPoly M h q ≠ 0 := mobPullPoly_ne_zero hq hqM hh
  apply mul_right_cancel₀ (mul_ne_zero hmp_ne hmq_ne)
  rw [gdet_gmul, map_mul]
  change (mobPullPoly (M - 2) (gmul g h) p * q * (C (gdet g) * C (gdet h))) *
      (mobPullPoly (M - 2) h p * mobPullPoly M h q) =
    (mobPullPoly M (gmul g h) q * p) * (mobPullPoly (M - 2) h p * mobPullPoly M h q)
  calc (mobPullPoly (M - 2) (gmul g h) p * q * (C (gdet g) * C (gdet h))) *
        (mobPullPoly (M - 2) h p * mobPullPoly M h q)
      = (C (gdet g) * (mobPullPoly (M - 2) (gmul g h) p * mobPullPoly M h q)) *
        (mobPullPoly (M - 2) h p * q * C (gdet h)) := by ring
    _ = (mobPullPoly M (gmul g h) q * mobPullPoly (M - 2) h p) *
        (mobPullPoly M h q * p) := by rw [h1', h2]
    _ = (mobPullPoly M (gmul g h) q * p) * (mobPullPoly (M - 2) h p * mobPullPoly M h q) := by ring

theorem oneFormInv_gadj [Infinite K] {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (h1 : OneFormInv p q g) :
    OneFormInv p q (gadj g) := by
  have _ := hp
  have _ := hq
  set M := degBound p q
  have hpM : p.natDegree ≤ M - 2 := by simp [M, degBound]; omega
  have hqM : q.natDegree ≤ M := le_max_right _ _
  have h2M : 2 ≤ M := le_trans (by omega) (le_max_left _ _)
  unfold OneFormInv at h1 ⊢
  have h1' := congrArg (mobPullPoly ((M - 2) + M) (gadj g)) h1
  have hga : gdet (gadj g) ≠ 0 := by rwa [gdet_gadj]
  rw [mul_comm _ (C (gdet g)), mobPullPoly_C_mul,
    mobPullPoly_mul (natDegree_mobPullPoly_le (M - 2) g p) hqM (gadj g) hga,
    mobPullPoly_gmul hpM hg hga, Nat.add_comm (M - 2) M,
    mobPullPoly_mul (natDegree_mobPullPoly_le M g q) hpM (gadj g) hga,
    mobPullPoly_gmul hqM hg hga, gmul_gadj] at h1'
  have e : (gdet g, (0 : K), (0 : K), gdet g) =
      (gdet g * (1, (0 : K), (0 : K), (1 : K)).1, gdet g * (1, (0 : K), (0 : K), (1 : K)).2.1,
       gdet g * (1, (0 : K), (0 : K), (1 : K)).2.2.1, gdet g * (1, (0 : K), (0 : K), (1 : K)).2.2.2) := by
    simp
  rw [e, mobPullPoly_smul, mobPullPoly_smul, mobPullPoly_id hpM, mobPullPoly_id hqM] at h1'
  rw [gdet_gadj]
  have hne : (C (gdet g ^ (M - 1)) : Polynomial K) ≠ 0 := C_ne_zero.mpr (pow_ne_zero _ hg)
  apply mul_left_cancel₀ hne
  have hpow1 : C (gdet g ^ (M - 1)) * C (gdet g) = C (gdet g ^ M) := by
    rw [← map_mul]; congr 1; rw [← pow_succ]; congr 1; omega
  have hpow2 : C (gdet g) * C (gdet g ^ (M - 2)) = C (gdet g ^ (M - 1)) := by
    rw [← map_mul]; congr 1; rw [← pow_succ']; congr 1; omega
  calc C (gdet g ^ (M - 1)) * (mobPullPoly (M - 2) (gadj g) p * q * C (gdet g))
      = (C (gdet g ^ (M - 1)) * C (gdet g)) * q * mobPullPoly (M - 2) (gadj g) p := by ring
    _ = C (gdet g ^ M) * q * mobPullPoly (M - 2) (gadj g) p := by rw [hpow1]
    _ = C (gdet g) * (C (gdet g ^ (M - 2)) * p * mobPullPoly M (gadj g) q) := h1'.symm
    _ = (C (gdet g) * C (gdet g ^ (M - 2))) * (mobPullPoly M (gadj g) q * p) := by ring
    _ = C (gdet g ^ (M - 1)) * (mobPullPoly M (gadj g) q * p) := by rw [hpow2]

private theorem rootMultiplicity_X_pow_eq (n : ℕ) (r : K) :
    (X ^ n : Polynomial K).rootMultiplicity r = if r = 0 then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n X_ne_zero) X_ne_zero), ih]
    have hX : (X : Polynomial K).rootMultiplicity r = if r = 0 then 1 else 0 := by
      have h : (X : Polynomial K) = X - C 0 := by simp
      rw [h, rootMultiplicity_X_sub_C]
    rw [hX]
    split_ifs <;> simp

/-- **Purely algebraic dichotomy for Möbius-invariant rational 1-forms**:
Over `[Field K] [IsAlgClosed K] [CharZero K]`, if `ω = (p/q) dt` (`p, q ≠ 0`) is invariant under
an infinite family `G : ℕ → K × K × K × K` of pairwise non-proportional invertible Möbius maps,
then there exist `β ∈ GL₂(K)` (`gdet β ≠ 0`) and `κ ∈ Kˣ` such that either:
* `β^* ω = κ dy` (`mobPullPoly (M - 2) β p * C (gdet β) = C κ * mobPullPoly M β q`), or
* `β^* ω = (κ / y) dy` (`mobPullPoly (M - 2) β p * C (gdet β) * X = C κ * mobPullPoly M β q`). -/
theorem mobius_one_form_dichotomy [IsAlgClosed K] [CharZero K] {p q : Polynomial K}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (G : ℕ → K × K × K × K) (hdet : ∀ n, gdet (G n) ≠ 0)
    (hinv : ∀ n, OneFormInv p q (G n))
    (hnp : ∀ i j, i ≠ j → ¬ MobProp (G i) (G j)) :
    ∃ (β : K × K × K × K) (κ : K), gdet β ≠ 0 ∧ κ ≠ 0 ∧
      (mobPullPoly (degBound p q - 2) β p * C (gdet β) = C κ * mobPullPoly (degBound p q) β q ∨
       mobPullPoly (degBound p q - 2) β p * C (gdet β) * X = C κ * mobPullPoly (degBound p q) β q) := by
  let S : Finset (Option K) :=
    (insert none (p.roots.toFinset.image some ∪ q.roots.toFinset.image some)).filter
      (fun x ↦ ordOneForm p q x ≠ 0)
  have hmemS : ∀ x : Option K, x ∈ S ↔ ordOneForm p q x ≠ 0 := by
    intro x
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.mem_roots hq, and_iff_right_iff_imp]
    intro hne
    cases x with
    | none => left; rfl
    | some r =>
      right
      by_contra hneither
      push Not at hneither
      have hrp : p.rootMultiplicity r = 0 :=
        Polynomial.rootMultiplicity_eq_zero_iff.mpr fun h ↦ False.elim (hneither.1 r h rfl)
      have hrq : q.rootMultiplicity r = 0 :=
        Polynomial.rootMultiplicity_eq_zero_iff.mpr fun h ↦ False.elim (hneither.2 r h rfl)
      exact hne (by simp [ordOneForm, hrp, hrq])
  have hactS : ∀ n, ∀ x ∈ S, mobAct (G n) x ∈ S := fun n x hx ↦
    (hmemS _).mpr (by rw [ordOneForm_mobAct_of_inv hp hq (hdet n) (hinv n)]; exact (hmemS x).mp hx)
  have hcard_le_two : S.card ≤ 2 := by
    by_contra hgt
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hS1 : (S.erase x₁).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx₁]; omega)
    obtain ⟨x₂, hx₂⟩ := hS1
    have h12 : x₁ ≠ x₂ := (Finset.ne_of_mem_erase hx₂).symm
    have hx₂S : x₂ ∈ S := Finset.mem_of_mem_erase hx₂
    have hS2 : ((S.erase x₁).erase x₂).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx₂, Finset.card_erase_of_mem hx₁]; omega)
    obtain ⟨x₃, hx₃⟩ := hS2
    have h23 : x₂ ≠ x₃ := (Finset.ne_of_mem_erase hx₃).symm
    have h13 : x₁ ≠ x₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₃)).symm
    have hx₃S : x₃ ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₃)
    let φ : ℕ → (S × S × S) := fun n ↦
      (⟨mobAct (G n) x₁, hactS n x₁ hx₁⟩, ⟨mobAct (G n) x₂, hactS n x₂ hx₂S⟩,
        ⟨mobAct (G n) x₃, hactS n x₃ hx₃S⟩)
    obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite φ
    have h1 : mobAct (G i) x₁ = mobAct (G j) x₁ := congrArg (fun t ↦ (t.1 : Option K)) hEq
    have h2 : mobAct (G i) x₂ = mobAct (G j) x₂ := congrArg (fun t ↦ (t.2.1 : Option K)) hEq
    have h3' : mobAct (G i) x₃ = mobAct (G j) x₃ := congrArg (fun t ↦ (t.2.2 : Option K)) hEq
    let h := gmul (gadj (G j)) (G i)
    have hh : gdet h ≠ 0 := by rw [gdet_gmul, gdet_gadj]; exact mul_ne_zero (hdet j) (hdet i)
    have hfix : ∀ x, mobAct (G i) x = mobAct (G j) x → mobAct h x = x := fun x hx ↦ by
      rw [mobAct_gmul (by rw [gdet_gadj]; exact hdet j) (hdet i), hx, mobAct_gadj_left (hdet j)]
    obtain ⟨k, hk, hhk⟩ := mobProp_id_of_three_fixed hh h12 h13 h23 (hfix x₁ h1) (hfix x₂ h2) (hfix x₃ h3')
    apply hnp i j hij
    have hmul : gmul (G j) h = (gdet (G j) * (G i).1, gdet (G j) * (G i).2.1,
        gdet (G j) * (G i).2.2.1, gdet (G j) * (G i).2.2.2) := by
      simp only [h, gmul, gadj, gdet, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    rw [hhk] at hmul
    simp only [gmul, mul_one, mul_zero, add_zero, zero_add] at hmul
    have hd : gdet (G j) ≠ 0 := hdet j
    rcases hGi : G i with ⟨a₁, b₁, c₁, d₁⟩
    rcases hGj : G j with ⟨a₂, b₂, c₂, d₂⟩
    rw [hGi] at hmul
    rw [hGj] at hmul hd
    refine ⟨k / gdet (a₂, b₂, c₂, d₂), div_ne_zero hk hd, ?_⟩
    simp only [Prod.mk.injEq] at hmul ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hd]; linear_combination -hmul.1
    · rw [div_mul_eq_mul_div, eq_div_iff hd]; linear_combination -hmul.2.1
    · rw [div_mul_eq_mul_div, eq_div_iff hd]; linear_combination -hmul.2.2.1
    · rw [div_mul_eq_mul_div, eq_div_iff hd]; linear_combination -hmul.2.2.2
  have hS_ne : S.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have h0 : ∀ x, ordOneForm p q x = 0 := fun x ↦ by
      by_contra hnz
      have : x ∈ S := (hmemS x).mpr hnz
      rw [hE] at this; exact Finset.notMem_empty x this
    have hinf : (q.natDegree : ℤ) - (p.natDegree : ℤ) - 2 = 0 := h0 none
    have hfin : ∀ r : K, p.rootMultiplicity r = q.rootMultiplicity r := fun r ↦ by
      have := h0 (some r); simp only [ordOneForm] at this; omega
    have hroots : p.roots = q.roots := by
      ext r; rw [Polynomial.count_roots, Polynomial.count_roots, hfin r]
    have hdeg_eq : p.natDegree = q.natDegree := by
      rw [(IsAlgClosed.splits p).natDegree_eq_card_roots,
        (IsAlgClosed.splits q).natDegree_eq_card_roots, hroots]
    omega
  set M := degBound p q
  have hpM : p.natDegree ≤ M - 2 := by simp [M, degBound]; omega
  have hqM : q.natDegree ≤ M := le_max_right _ _
  have h2M : 2 ≤ M := le_trans (by omega) (le_max_left _ _)
  have mk_to_inf : ∀ x₀ : Option K, ∃ β : K × K × K × K, gdet β ≠ 0 ∧ mobAct β none = x₀ := by
    intro x₀
    cases x₀ with
    | none => exact ⟨(1, 0, 0, 1), by simp [gdet], by simp [mobAct]⟩
    | some r => exact ⟨(r, 1, 1, 0), by simp [gdet], by simp [mobAct]⟩
  have mk_zero_inf : ∀ x₁ x₂ : Option K, x₁ ≠ x₂ →
      ∃ β : K × K × K × K, gdet β ≠ 0 ∧ mobAct β (some 0) = x₁ ∧ mobAct β none = x₂ := by
    intro x₁ x₂ h12
    cases x₁ with
    | none =>
      cases x₂ with
      | none => exact (h12 rfl).elim
      | some r₂ => exact ⟨(r₂, 1, 1, 0), by simp [gdet], by simp [mobAct], by simp [mobAct]⟩
    | some r₁ =>
      cases x₂ with
      | none => exact ⟨(1, r₁, 0, 1), by simp [gdet], by simp [mobAct], by simp [mobAct]⟩
      | some r₂ =>
        have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h12 (congrArg some h.symm))
        refine ⟨(r₂, r₁, 1, 1), by simp [gdet]; exact hne, ?_, by simp [mobAct]⟩
        simp [mobAct]
  rcases Nat.le_iff_lt_or_eq.mp hcard_le_two with hlt2 | hcard2
  · have hcard1 : S.card = 1 := by have := Finset.card_pos.mpr hS_ne; omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcard1
    obtain ⟨β, hβ, hβinf⟩ := mk_to_inf x₀
    set p' := mobPullPoly (M - 2) β p
    set q' := mobPullPoly M β q
    have hp' : p' ≠ 0 := mobPullPoly_ne_zero hp hpM hβ
    have hq' : q' ≠ 0 := mobPullPoly_ne_zero hq hqM hβ
    have hrm_eq : ∀ r : K, p'.rootMultiplicity r = q'.rootMultiplicity r := by
      intro r
      have hne : mobAct β (some r) ≠ x₀ := by
        rw [← hβinf]; exact fun h ↦ Option.some_ne_none r (mobAct_injective hβ h)
      have hnotS : mobAct β (some r) ∉ S := by rw [hx₀]; simpa using hne
      have h0 : ordOneForm p q (mobAct β (some r)) = 0 := by
        by_contra hnz; exact hnotS ((hmemS _).mpr hnz)
      rw [ordOneForm_eq_ordHom, ← ordHom_mobPullPoly hp hpM hβ, ← ordHom_mobPullPoly hq hqM hβ] at h0
      simp only [ordHom] at h0
      change (p'.rootMultiplicity r : ℤ) - (q'.rootMultiplicity r : ℤ) = 0 at h0
      omega
    have hroots : p'.roots = q'.roots := by
      ext r; rw [Polynomial.count_roots, Polynomial.count_roots, hrm_eq r]
    have hlc_p : p'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp'
    have hlc_q : q'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq'
    have hmul_eq : C q'.leadingCoeff * p' = C p'.leadingCoeff * q' := by
      have hp_fac := (IsAlgClosed.splits p').eq_prod_roots
      have hq_fac := (IsAlgClosed.splits q').eq_prod_roots
      conv_lhs => rw [hp_fac]
      conv_rhs => rw [hq_fac, ← hroots]
      ring
    set κ : K := (p'.leadingCoeff * gdet β) / q'.leadingCoeff
    have hκ : κ ≠ 0 := div_ne_zero (mul_ne_zero hlc_p hβ) hlc_q
    refine ⟨β, κ, hβ, hκ, Or.inl ?_⟩
    apply mul_left_cancel₀ (C_ne_zero.mpr hlc_q)
    have h1 : C q'.leadingCoeff * C κ = C p'.leadingCoeff * C (gdet β) := by
      rw [← map_mul, ← map_mul]; congr 1; simp only [κ]; field_simp
    calc C q'.leadingCoeff * (p' * C (gdet β))
        = (C q'.leadingCoeff * p') * C (gdet β) := by ring
      _ = (C p'.leadingCoeff * q') * C (gdet β) := by rw [hmul_eq]
      _ = (C p'.leadingCoeff * C (gdet β)) * q' := by ring
      _ = (C q'.leadingCoeff * C κ) * q' := by rw [← h1]
      _ = C q'.leadingCoeff * (C κ * q') := by ring
  · obtain ⟨x₁, x₂, h12, hx12⟩ := Finset.card_eq_two.mp hcard2
    obtain ⟨β, hβ, hβ0, hβinf⟩ := mk_zero_inf x₁ x₂ h12
    set p' := mobPullPoly (M - 2) β p
    set q' := mobPullPoly M β q
    have hp' : p' ≠ 0 := mobPullPoly_ne_zero hp hpM hβ
    have hq' : q' ≠ 0 := mobPullPoly_ne_zero hq hqM hβ
    have hrm_ne : ∀ r : K, r ≠ 0 → p'.rootMultiplicity r = q'.rootMultiplicity r := by
      intro r hr
      have hne1 : mobAct β (some r) ≠ x₁ := by
        rw [← hβ0]; exact fun h ↦ hr (Option.some.inj (mobAct_injective hβ h))
      have hne2 : mobAct β (some r) ≠ x₂ := by
        rw [← hβinf]; exact fun h ↦ Option.some_ne_none r (mobAct_injective hβ h)
      have hnotS : mobAct β (some r) ∉ S := by rw [hx12]; simp [hne1, hne2]
      have h0 : ordOneForm p q (mobAct β (some r)) = 0 := by
        by_contra hnz; exact hnotS ((hmemS _).mpr hnz)
      rw [ordOneForm_eq_ordHom, ← ordHom_mobPullPoly hp hpM hβ, ← ordHom_mobPullPoly hq hqM hβ] at h0
      simp only [ordHom] at h0
      change (p'.rootMultiplicity r : ℤ) - (q'.rootMultiplicity r : ℤ) = 0 at h0
      omega
    have hlc_p : p'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp'
    have hlc_q : q'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq'
    have hpow_eq : C q'.leadingCoeff * p' * X ^ q'.rootMultiplicity 0 =
        C p'.leadingCoeff * q' * X ^ p'.rootMultiplicity 0 := by
      have hroots_eq : (p' * X ^ q'.rootMultiplicity 0).roots =
          (q' * X ^ p'.rootMultiplicity 0).roots := by
        ext r
        rw [Polynomial.count_roots, Polynomial.count_roots,
          rootMultiplicity_mul (mul_ne_zero hp' (pow_ne_zero _ X_ne_zero)),
          rootMultiplicity_mul (mul_ne_zero hq' (pow_ne_zero _ X_ne_zero)),
          rootMultiplicity_X_pow_eq, rootMultiplicity_X_pow_eq]
        by_cases hr : r = 0
        · subst hr; simp; ring
        · simp [hr, hrm_ne r hr]
      have hp1 := (IsAlgClosed.splits (p' * X ^ q'.rootMultiplicity 0)).eq_prod_roots
      have hq1 := (IsAlgClosed.splits (q' * X ^ p'.rootMultiplicity 0)).eq_prod_roots
      have hlc1 : (p' * X ^ q'.rootMultiplicity 0).leadingCoeff = p'.leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_X_pow, mul_one]
      have hlc2 : (q' * X ^ p'.rootMultiplicity 0).leadingCoeff = q'.leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_X_pow, mul_one]
      rw [hlc1] at hp1; rw [hlc2] at hq1
      have hprod_eq : C q'.leadingCoeff * (p' * X ^ q'.rootMultiplicity 0) =
          C p'.leadingCoeff * (q' * X ^ p'.rootMultiplicity 0) := by
        rw [hp1, hq1, hroots_eq]; ring
      linear_combination hprod_eq
    let φ : ℕ → S × S := fun n ↦
      (⟨mobAct (G n) x₁, hactS n x₁ (by rw [hx12]; simp)⟩,
       ⟨mobAct (G n) x₂, hactS n x₂ (by rw [hx12]; simp)⟩)
    obtain ⟨v₀, hv₀_inf⟩ := Finite.exists_infinite_fiber φ
    obtain ⟨n₀, hn₀⟩ := hv₀_inf.nonempty
    have hdiag : ∀ n ∈ φ ⁻¹' {v₀},
        ∃ lam : K, lam ≠ 0 ∧ MobProp (gmul (gadj β) (gmul (gmul (gadj (G n₀)) (G n)) β)) (lam, 0, 0, 1) ∧
          lam ^ (p'.rootMultiplicity 0 + 1) = lam ^ (q'.rootMultiplicity 0) := by
      intro n hn
      let h0 := gmul (gadj (G n₀)) (G n)
      have hh0 : gdet h0 ≠ 0 := by rw [gdet_gmul, gdet_gadj]; exact mul_ne_zero (hdet n₀) (hdet n)
      let H := gmul (gadj β) (gmul h0 β)
      have hH : gdet H ≠ 0 := by
        rw [gdet_gmul, gdet_gmul, gdet_gadj]; exact mul_ne_zero hβ (mul_ne_zero hh0 hβ)
      have hfix1 : mobAct h0 x₁ = x₁ := by
        have hEq : mobAct (G n) x₁ = mobAct (G n₀) x₁ := by
          have : φ n = φ n₀ := hn.trans hn₀.symm
          exact congrArg (fun t ↦ (t.1 : Option K)) this
        rw [mobAct_gmul (by rw [gdet_gadj]; exact hdet n₀) (hdet n), hEq, mobAct_gadj_left (hdet n₀)]
      have hfix2 : mobAct h0 x₂ = x₂ := by
        have hEq : mobAct (G n) x₂ = mobAct (G n₀) x₂ := by
          have : φ n = φ n₀ := hn.trans hn₀.symm
          exact congrArg (fun t ↦ (t.2 : Option K)) this
        rw [mobAct_gmul (by rw [gdet_gadj]; exact hdet n₀) (hdet n), hEq, mobAct_gadj_left (hdet n₀)]
      have hH0 : mobAct H (some 0) = some 0 := by
        rw [mobAct_gmul (by rw [gdet_gadj]; exact hβ) (by rw [gdet_gmul]; exact mul_ne_zero hh0 hβ),
          mobAct_gmul hh0 hβ, hβ0, hfix1, ← hβ0, mobAct_gadj_left hβ]
      have hHinf : mobAct H none = none := by
        rw [mobAct_gmul (by rw [gdet_gadj]; exact hβ) (by rw [gdet_gmul]; exact mul_ne_zero hh0 hβ),
          mobAct_gmul hh0 hβ, hβinf, hfix2, ← hβinf, mobAct_gadj_left hβ]
      have hHc : H.2.2.1 = 0 := by
        simp only [mobAct] at hHinf
        by_cases h : H.2.2.1 = 0
        · exact h
        · rw [ite_eq_right h] at hHinf; exact absurd hHinf (by simp)
      have hHd : H.2.2.2 ≠ 0 := fun h0' ↦ hH (by simp [gdet, hHc, h0'])
      have hHa : H.1 ≠ 0 := fun h0' ↦ hH (by simp [gdet, hHc, h0'])
      have hHb : H.2.1 = 0 := by
        simp only [mobAct, hHc, zero_add, hHd, ↓reduceIte, mul_zero, Option.some.injEq] at hH0
        exact (div_eq_zero_iff.mp hH0).resolve_right hHd
      set lam : K := H.1 / H.2.2.2
      have hlam : lam ≠ 0 := div_ne_zero hHa hHd
      have hH_eq : H = (H.2.2.2 * lam, H.2.2.2 * 0, H.2.2.2 * 0, H.2.2.2 * 1) := by
        obtain ⟨ha, hb, hc, hd⟩ := H
        simp only at hHc hHb hHd hHa lam ⊢
        simp only [Prod.mk.injEq, hHb, hHc, lam]
        exact ⟨by field_simp, by ring, by ring, by ring⟩
      have hHprop : MobProp H (lam, 0, 0, 1) := ⟨H.2.2.2, hHd, hH_eq⟩
      have hinv_h0 : OneFormInv p q h0 :=
        oneFormInv_gmul hp hq (by rw [gdet_gadj]; exact hdet n₀) (hdet n)
          (oneFormInv_gadj hp hq (hdet n₀) (hinv n₀)) (hinv n)
      have hcomm : gmul β H =
          (gdet β * (gmul h0 β).1, gdet β * (gmul h0 β).2.1,
           gdet β * (gmul h0 β).2.2.1, gdet β * (gmul h0 β).2.2.2) := by
        simp only [H, gmul, gadj, gdet, Prod.mk.injEq]
        refine ⟨by ring, by ring, by ring, by ring⟩
      have hpull := congrArg (mobPullPoly ((M - 2) + M) β) hinv_h0
      rw [mul_comm _ (C (gdet h0)), mobPullPoly_C_mul,
        mobPullPoly_mul (natDegree_mobPullPoly_le (M - 2) h0 p) hqM β hβ,
        mobPullPoly_gmul hpM hh0 hβ, Nat.add_comm (M - 2) M,
        mobPullPoly_mul (natDegree_mobPullPoly_le M h0 q) hpM β hβ,
        mobPullPoly_gmul hqM hh0 hβ] at hpull
      have hD_rel : ∀ (D : ℕ) (f : Polynomial K), f.natDegree ≤ D →
          C (gdet β ^ D) * mobPullPoly D (gmul h0 β) f =
            C (H.2.2.2 ^ D) * mobPullPoly D (lam, 0, 0, 1) (mobPullPoly D β f) := by
        intro D f hfD
        rw [← mobPullPoly_smul, ← hcomm, ← mobPullPoly_gmul hfD hβ hH]
        conv_lhs => rw [hH_eq]
        exact mobPullPoly_smul D H.2.2.2 (lam, 0, 0, 1) (mobPullPoly D β f)
      have hhpull_lam : C lam * mobPullPoly (M - 2) (lam, 0, 0, 1) p' * q' =
          mobPullPoly M (lam, 0, 0, 1) q' * p' := by
        have hdet_eq : lam * H.2.2.2 ^ 2 = gdet β ^ 2 * gdet h0 := by
          have hc' := congrArg gdet hcomm
          rw [gdet_gmul] at hc'
          have h4 : gdet (gdet β * (gmul h0 β).1, gdet β * (gmul h0 β).2.1,
              gdet β * (gmul h0 β).2.2.1, gdet β * (gmul h0 β).2.2.2) =
              gdet β ^ 2 * (gdet h0 * gdet β) := by
            simp only [gdet, gmul]; ring
          rw [h4] at hc'
          have hHdet : gdet H = lam * H.2.2.2 ^ 2 := by
            rw [hH_eq]; simp only [gdet]; ring
          rw [hHdet] at hc'
          exact mul_left_cancel₀ hβ (by linear_combination hc')
        have h1 := hD_rel (M - 2) p hpM
        have h2 := hD_rel M q hqM
        have hM_split : M = (M - 2) + 2 := by omega
        apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero M hβ))
        apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero M hHd))
        have hβ2 : gdet β ^ M = gdet β ^ 2 * gdet β ^ (M - 2) := by
          conv_lhs => rw [hM_split]; rw [pow_add, mul_comm]
        have hd2 : H.2.2.2 ^ M = H.2.2.2 ^ 2 * H.2.2.2 ^ (M - 2) := by
          conv_lhs => rw [hM_split]; rw [pow_add, mul_comm]
        calc C (H.2.2.2 ^ M) * (C (gdet β ^ M) * (C lam * mobPullPoly (M - 2) (lam, 0, 0, 1) p' * q'))
            = C (lam * H.2.2.2 ^ 2) * C (gdet β ^ M) * (C (H.2.2.2 ^ (M - 2)) * mobPullPoly (M - 2) (lam, 0, 0, 1) p') * q' := by
              rw [hd2, map_mul, map_mul]; ring
          _ = C (gdet β ^ 2 * gdet h0) * C (gdet β ^ M) * (C (gdet β ^ (M - 2)) * mobPullPoly (M - 2) (gmul h0 β) p) * q' := by
              rw [hdet_eq, ← h1]
          _ = C (gdet β ^ M) * C (gdet β ^ M) * (C (gdet h0) * (mobPullPoly (M - 2) (gmul h0 β) p * q')) := by
              rw [hβ2]; simp only [map_mul]; ring
          _ = C (gdet β ^ M) * C (gdet β ^ M) * (mobPullPoly M (gmul h0 β) q * p') := by
              rw [hpull]
          _ = C (gdet β ^ M) * ((C (gdet β ^ M) * mobPullPoly M (gmul h0 β) q) * p') := by ring
          _ = C (gdet β ^ M) * ((C (H.2.2.2 ^ M) * mobPullPoly M (lam, 0, 0, 1) q') * p') := by rw [h2]
          _ = C (H.2.2.2 ^ M) * (C (gdet β ^ M) * (mobPullPoly M (lam, 0, 0, 1) q' * p')) := by ring
      have hcomp_lam : ∀ (D : ℕ) (f : Polynomial K), f.natDegree ≤ D →
          mobPullPoly D (lam, 0, 0, 1) f = f.comp (C lam * X) := by
        intro D f hfD
        simp only [mobPullPoly, map_zero, add_zero, zero_mul, zero_add, map_one, one_pow, mul_one]
        conv_rhs => rw [Polynomial.as_sum_range' f (D + 1) (Nat.lt_succ_of_le hfD)]
        rw [Polynomial.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp]
      rw [hcomp_lam (M - 2) p' (natDegree_mobPullPoly_le _ β p),
        hcomp_lam M q' (natDegree_mobPullPoly_le _ β q)] at hhpull_lam
      have hpow_comp := congrArg (fun F : Polynomial K ↦ F.comp (C lam * X)) hpow_eq
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        mul_pow] at hpow_comp
      have hfinal : C (lam ^ (p'.rootMultiplicity 0 + 1)) *
          (C q'.leadingCoeff * p' * q'.comp (C lam * X) * X ^ q'.rootMultiplicity 0) =
          C (lam ^ q'.rootMultiplicity 0) *
          (C q'.leadingCoeff * p' * q'.comp (C lam * X) * X ^ q'.rootMultiplicity 0) := by
        have hl1 : C q'.leadingCoeff * p'.comp (C lam * X) *
            (C lam ^ q'.rootMultiplicity 0 * X ^ q'.rootMultiplicity 0) =
            C p'.leadingCoeff * q'.comp (C lam * X) *
            (C lam ^ p'.rootMultiplicity 0 * X ^ p'.rootMultiplicity 0) := hpow_comp
        have hl2 : C (lam ^ (p'.rootMultiplicity 0 + 1)) = C lam * C lam ^ p'.rootMultiplicity 0 := by
          rw [pow_succ', map_mul, map_pow]
        have hl3 : C (lam ^ q'.rootMultiplicity 0) = C lam ^ q'.rootMultiplicity 0 := by rw [map_pow]
        rw [hl2, hl3]
        calc C lam * C lam ^ p'.rootMultiplicity 0 *
              (C q'.leadingCoeff * p' * q'.comp (C lam * X) * X ^ q'.rootMultiplicity 0)
            = C lam * C lam ^ p'.rootMultiplicity 0 * q'.comp (C lam * X) *
              (C q'.leadingCoeff * p' * X ^ q'.rootMultiplicity 0) := by ring
          _ = C lam * C lam ^ p'.rootMultiplicity 0 * q'.comp (C lam * X) *
              (C p'.leadingCoeff * q' * X ^ p'.rootMultiplicity 0) := by rw [hpow_eq]
          _ = C lam * q' *
              (C p'.leadingCoeff * q'.comp (C lam * X) *
                (C lam ^ p'.rootMultiplicity 0 * X ^ p'.rootMultiplicity 0)) := by ring
          _ = C lam * q' *
              (C q'.leadingCoeff * p'.comp (C lam * X) *
                (C lam ^ q'.rootMultiplicity 0 * X ^ q'.rootMultiplicity 0)) := by rw [← hl1]
          _ = C q'.leadingCoeff * C lam ^ q'.rootMultiplicity 0 * X ^ q'.rootMultiplicity 0 *
              (C lam * p'.comp (C lam * X) * q') := by ring
          _ = C q'.leadingCoeff * C lam ^ q'.rootMultiplicity 0 * X ^ q'.rootMultiplicity 0 *
              (q'.comp (C lam * X) * p') := by rw [hhpull_lam]
          _ = C lam ^ q'.rootMultiplicity 0 *
              (C q'.leadingCoeff * p' * q'.comp (C lam * X) * X ^ q'.rootMultiplicity 0) := by ring
      have hq'comp_ne : q'.comp (C lam * X) ≠ 0 := by
        rw [← hcomp_lam M q' (natDegree_mobPullPoly_le _ β q)]
        exact mobPullPoly_ne_zero hq' (natDegree_mobPullPoly_le _ β q) (by simp [gdet, hlam])
      have hnz : C q'.leadingCoeff * p' * q'.comp (C lam * X) * X ^ q'.rootMultiplicity 0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hlc_q) hp') hq'comp_ne)
          (pow_ne_zero _ X_ne_zero)
      have hC_eq := mul_right_cancel₀ hnz hfinal
      exact ⟨lam, hlam, hHprop, C_injective hC_eq⟩
    have hexp_eq : p'.rootMultiplicity 0 + 1 = q'.rootMultiplicity 0 := by
      by_contra hne
      choose lam hlam_ne hlam_prop hlam_pow using hdiag
      let d : ℕ := if p'.rootMultiplicity 0 + 1 < q'.rootMultiplicity 0
        then q'.rootMultiplicity 0 - (p'.rootMultiplicity 0 + 1)
        else (p'.rootMultiplicity 0 + 1) - q'.rootMultiplicity 0
      have hd_pos : 0 < d := by simp only [d]; split_ifs <;> omega
      let poly : Polynomial K := X ^ d - C 1
      have hpoly_ne : poly ≠ 0 := by
        intro h0
        have hdeg := congrArg Polynomial.natDegree h0
        simp only [poly] at hdeg
        rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
        omega
      have hroot : ∀ n (hn : n ∈ φ ⁻¹' {v₀}), lam n hn ∈ poly.roots.toFinset := by
        intro n hn
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
        simp only [poly, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_C]
        have hpw := hlam_pow n hn
        have hnz := hlam_ne n hn
        have h1 : (lam n hn) ^ d = 1 := by
          simp only [d]
          split_ifs with hlt
          · have hadd : (p'.rootMultiplicity 0 + 1) + (q'.rootMultiplicity 0 - (p'.rootMultiplicity 0 + 1)) =
                q'.rootMultiplicity 0 := by omega
            apply mul_left_cancel₀ (pow_ne_zero (p'.rootMultiplicity 0 + 1) hnz)
            rw [← pow_add, hadd, mul_one, hpw]
          · have hadd : q'.rootMultiplicity 0 + ((p'.rootMultiplicity 0 + 1) - q'.rootMultiplicity 0) =
                p'.rootMultiplicity 0 + 1 := by omega
            apply mul_left_cancel₀ (pow_ne_zero (q'.rootMultiplicity 0) hnz)
            rw [← pow_add, hadd, mul_one, ← hpw]
        rw [h1, sub_self]
      have _ : Infinite {n // n ∈ φ ⁻¹' {v₀}} := hv₀_inf
      let ψ : {n // n ∈ φ ⁻¹' {v₀}} → poly.roots.toFinset :=
        fun ⟨n, hn⟩ ↦ ⟨lam n hn, hroot n hn⟩
      obtain ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩, hne12, hEq⟩ := Finite.exists_ne_map_eq_of_infinite ψ
      have hn12 : n₁ ≠ n₂ := fun h ↦ hne12 (Subtype.ext h)
      have hlam_eq : lam n₁ hn₁ = lam n₂ hn₂ := congrArg Subtype.val hEq
      obtain ⟨k₁, hk₁, hP1⟩ := hlam_prop n₁ hn₁
      obtain ⟨k₂, hk₂, hP2⟩ := hlam_prop n₂ hn₂
      rw [hlam_eq] at hP1
      apply hnp n₁ n₂ hn12
      have hrel : gmul (gadj β) (gmul (gmul (gadj (G n₀)) (G n₁)) β) =
          ((k₁ / k₂) * (gmul (gadj β) (gmul (gmul (gadj (G n₀)) (G n₂)) β)).1,
           (k₁ / k₂) * (gmul (gadj β) (gmul (gmul (gadj (G n₀)) (G n₂)) β)).2.1,
           (k₁ / k₂) * (gmul (gadj β) (gmul (gmul (gadj (G n₀)) (G n₂)) β)).2.2.1,
           (k₁ / k₂) * (gmul (gadj β) (gmul (gmul (gadj (G n₀)) (G n₂)) β)).2.2.2) := by
        rw [hP1, hP2]
        simp only [Prod.mk.injEq]
        refine ⟨by field_simp, by ring, by ring, by field_simp⟩
      have hcancel : ∀ M : K × K × K × K,
          gmul (gmul (G n₀) β) (gmul (gmul (gadj β) (gmul (gmul (gadj (G n₀)) M) β)) (gadj β)) =
            ((gdet (G n₀) * gdet β ^ 2) * M.1, (gdet (G n₀) * gdet β ^ 2) * M.2.1,
             (gdet (G n₀) * gdet β ^ 2) * M.2.2.1, (gdet (G n₀) * gdet β ^ 2) * M.2.2.2) := by
        intro M
        simp only [gmul, gadj, gdet, Prod.mk.injEq]
        refine ⟨by ring, by ring, by ring, by ring⟩
      have h1 := hcancel (G n₁)
      have h2 := hcancel (G n₂)
      rw [hrel] at h1
      have hsc : ∀ (s : K) (A B C' : K × K × K × K),
          gmul A (gmul (s * B.1, s * B.2.1, s * B.2.2.1, s * B.2.2.2) C') =
            (s * (gmul A (gmul B C')).1, s * (gmul A (gmul B C')).2.1,
             s * (gmul A (gmul B C')).2.2.1, s * (gmul A (gmul B C')).2.2.2) := by
        intro s A B C'; simp only [gmul, Prod.mk.injEq]
        refine ⟨by ring, by ring, by ring, by ring⟩
      rw [hsc, h2] at h1
      have hD : gdet (G n₀) * gdet β ^ 2 ≠ 0 := mul_ne_zero (hdet n₀) (pow_ne_zero 2 hβ)
      refine ⟨k₁ / k₂, div_ne_zero hk₁ hk₂, ?_⟩
      rcases hG1 : G n₁ with ⟨a₁, b₁, c₁, d₁⟩
      rcases hG2 : G n₂ with ⟨a₂, b₂, c₂, d₂⟩
      rw [hG1, hG2] at h1
      simp only [Prod.mk.injEq] at h1 ⊢
      refine ⟨mul_left_cancel₀ hD (by linear_combination -h1.1),
        mul_left_cancel₀ hD (by linear_combination -h1.2.1),
        mul_left_cancel₀ hD (by linear_combination -h1.2.2.1),
        mul_left_cancel₀ hD (by linear_combination -h1.2.2.2)⟩
    rw [← hexp_eq, pow_succ] at hpow_eq
    have hpow_eq' : C q'.leadingCoeff * p' * X = C p'.leadingCoeff * q' := by
      apply mul_right_cancel₀ (pow_ne_zero (p'.rootMultiplicity 0) X_ne_zero)
      linear_combination hpow_eq
    set κ : K := (p'.leadingCoeff * gdet β) / q'.leadingCoeff
    have hκ : κ ≠ 0 := div_ne_zero (mul_ne_zero hlc_p hβ) hlc_q
    refine ⟨β, κ, hβ, hκ, Or.inr ?_⟩
    apply mul_left_cancel₀ (C_ne_zero.mpr hlc_q)
    have h1 : C q'.leadingCoeff * C κ = C p'.leadingCoeff * C (gdet β) := by
      rw [← map_mul, ← map_mul]; congr 1; simp only [κ]; field_simp
    calc C q'.leadingCoeff * (p' * C (gdet β) * X)
        = (C q'.leadingCoeff * p' * X) * C (gdet β) := by ring
      _ = (C p'.leadingCoeff * q') * C (gdet β) := by rw [hpow_eq']
      _ = (C p'.leadingCoeff * C (gdet β)) * q' := by ring
      _ = (C q'.leadingCoeff * C κ) * q' := by rw [← h1]
      _ = C q'.leadingCoeff * (C κ * q') := by ring

end

end IntegrableSystems.CubeType.O2Direct
