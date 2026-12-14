/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2Direct.RationalSupport

/-!
# The multiplicative coefficient cocycle

Rational-function algebra for the reviewed one-slot argument, dossier §10.8.
The identity `R(s,t) S(x,s) = S(u,t) R(x,u)` is studied independently of the
cube equations that supply it.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotCocycle

open Function Finset MvPolynomial O2Direct RationalSupport

noncomputable section

variable {K : Type*} [Field K] {σ τ : Type*}

/-- A single coordinate as an embedding of a one-variable index set. -/
def singleEmb (i : σ) : Fin 1 ↪ σ := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- Evaluation of a one-variable rational function at a selected coordinate. -/
def single (i : σ) : RatF (Fin 1) K →ₐ[K] RatF σ K := ratRename (singleEmb i)

/-- Renaming a one-variable evaluation just renames its selected coordinate. -/
theorem ratRename_single (f : σ ↪ τ) (i : σ) (a : RatF (Fin 1) K) :
    ratRename f (single i a) = single (f i) a := by
  rw [single, ratRename_comp]
  rfl

/-- One-variable evaluation is injective. -/
theorem single_injective (i : σ) : Function.Injective (single (K := K) i) :=
  ratRename_injective (singleEmb i)

/-- Nonzero one-variable functions remain nonzero on a selected coordinate. -/
theorem single_ne_zero (i : σ) {a : RatF (Fin 1) K} (ha : a ≠ 0) : single i a ≠ 0 := by
  intro h
  exact ha (single_injective i (by simpa using h))

/-- Differentiation in the selected coordinate is ordinary one-variable differentiation. -/
theorem pderivFrac_single [DecidableEq σ] (i : σ) (a : RatF (Fin 1) K) :
    pderivFrac i (single i a) = single i (pderivFrac 0 a) :=
  pderivFrac_ratRename (singleEmb i) 0 a

/-- All other partial derivatives of a one-variable evaluation vanish. -/
theorem pderivFrac_single_omitted [DecidableEq σ] {i j : σ} (hji : j ≠ i)
    (a : RatF (Fin 1) K) : pderivFrac j (single i a) = 0 := by
  apply pderivFrac_ratRename_omitted (singleEmb i)
  rintro ⟨s, hs⟩
  exact hji hs.symm

/-- Two distinct coordinates as a two-variable embedding. -/
def pairEmb (i j : Fin 4) (hij : i ≠ j) : Fin 2 ↪ Fin 4 :=
  ⟨![i, j], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩

/-- Evaluation of a two-variable rational function at two selected independent coordinates. -/
def pair (i j : Fin 4) (hij : i ≠ j) : RatF (Fin 2) K →ₐ[K] RatF (Fin 4) K :=
  ratRename (pairEmb i j hij)

/-- Two-coordinate evaluation is injective. -/
theorem pair_injective (i j : Fin 4) (hij : i ≠ j) : Function.Injective (pair (K := K) i j hij) :=
  ratRename_injective (pairEmb i j hij)

/-- Two-coordinate evaluation preserves nonvanishing. -/
theorem pair_ne_zero (i j : Fin 4) (hij : i ≠ j) {r : RatF (Fin 2) K} (hr : r ≠ 0) :
    pair i j hij r ≠ 0 := by
  intro h
  exact hr (pair_injective i j hij (by simpa using h))

/-- The first argument of a two-variable evaluation selects its first coordinate. -/
theorem pair_single_zero (i j : Fin 4) (hij : i ≠ j) (a : RatF (Fin 1) K) :
    pair i j hij (single (0 : Fin 2) a) = single i a := by
  exact ratRename_single (pairEmb i j hij) 0 a

/-- The second argument selects its second coordinate. -/
theorem pair_single_one (i j : Fin 4) (hij : i ≠ j) (a : RatF (Fin 1) K) :
    pair i j hij (single (1 : Fin 2) a) = single j a := by
  exact ratRename_single (pairEmb i j hij) 1 a

/-- A two-variable evaluation omits all other coordinates. -/
theorem pderivFrac_pair_omitted (i j : Fin 4) (hij : i ≠ j) {u : Fin 4}
    (hui : u ≠ i) (huj : u ≠ j) (r : RatF (Fin 2) K) :
    pderivFrac u (pair i j hij r) = 0 := by
  apply pderivFrac_ratRename_omitted (pairEmb i j hij)
  rintro ⟨s, hs⟩
  fin_cases s
  · exact hui hs.symm
  · exact huj hs.symm

/-- The four independent-coordinate multiplicative path identity. -/
def Cocycle (R S : RatF (Fin 2) K) : Prop :=
  pair 1 3 (by decide) R * pair 0 1 (by decide) S =
    pair 2 3 (by decide) S * pair 0 2 (by decide) R

/-- The cocycle first forces multiplicative separation of its first two-variable function. -/
theorem exists_separated_of_cocycle [CharZero K] {R S : RatF (Fin 2) K}
    (hR : R ≠ 0) (hS : S ≠ 0) (h : Cocycle R S) :
    ∃ a b : RatF (Fin 1) K, a ≠ 0 ∧ b ≠ 0 ∧
      R = single (0 : Fin 2) a * single (1 : Fin 2) b := by
  have hS01 := pair_ne_zero 0 1 (by decide) hS
  have hS23 := pair_ne_zero 2 3 (by decide) hS
  have hratio : pair 1 3 (by decide) R / pair 2 3 (by decide) S =
      pair 0 2 (by decide) R / pair 0 1 (by decide) S := by
    field_simp
    exact h
  have hpd : pderivFrac 3 (pair 1 3 (by decide) R / pair 2 3 (by decide) S) = 0 := by
    rw [hratio, pderivFrac_div,
      pderivFrac_pair_omitted 0 2 (by decide) (by decide) (by decide),
      pderivFrac_pair_omitted 0 1 (by decide) (by decide) (by decide)]
    simp
  obtain ⟨a, b, ha, hb, haVars, hbVars, hab⟩ := exists_sep_mul_of_ratio
    (x := (3 : Fin 4)) (y := 1) (z := 2) (by decide) (by decide) (by decide)
    (pair_ne_zero 1 3 (by decide) hR) hS23
    (fun u hu3 hu1 ↦ pderivFrac_pair_omitted 1 3 (by decide) hu1 hu3 R)
    (fun u hu3 hu2 ↦ pderivFrac_pair_omitted 2 3 (by decide) hu2 hu3 S) hpd
  obtain ⟨b1, hb1⟩ := exists_ratRename_of_derivatives_eq_zero (singleEmb (3 : Fin 4))
    (r := a) (by intro u hu; exact haVars u (fun h ↦ hu ⟨0, h.symm⟩))
  obtain ⟨a1, ha1⟩ := exists_ratRename_of_derivatives_eq_zero (singleEmb (1 : Fin 4))
    (r := b) (by intro u hu; exact hbVars u (fun h ↦ hu ⟨0, h.symm⟩))
  have ha10 : a1 ≠ 0 := by intro h0; simp [h0] at ha1; exact hb ha1.symm
  have hb10 : b1 ≠ 0 := by intro h0; simp [h0] at hb1; exact ha hb1.symm
  refine ⟨a1, b1, ha10, hb10, ?_⟩
  apply pair_injective 1 3 (by decide)
  rw [map_mul, pair_single_zero, pair_single_one]
  change pair 1 3 (by decide) R = ratRename (singleEmb 1) a1 * ratRename (singleEmb 3) b1
  rw [ha1, hb1, hab, mul_comm]


/-- Partial derivatives in either retained coordinate commute with pair evaluation. -/
theorem pderivFrac_pair (i j : Fin 4) (hij : i ≠ j) (u : Fin 2) (r : RatF (Fin 2) K) :
    pderivFrac (pairEmb i j hij u) (pair i j hij r) = pair i j hij (pderivFrac u r) :=
  pderivFrac_ratRename (pairEmb i j hij) u r

/-- After the first coefficient separates, the second coefficient is a constant times
the quotient of the same first-variable factor at its two arguments. -/
theorem exists_normalized_second_of_cocycle [CharZero K] {R S : RatF (Fin 2) K}
    (hS : S ≠ 0) (h : Cocycle R S) {a b : RatF (Fin 1) K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hR : R = single (0 : Fin 2) a * single (1 : Fin 2) b) :
    ∃ k : K, k ≠ 0 ∧ S = algebraMap K (RatF (Fin 2) K) k *
      single (0 : Fin 2) a / single (1 : Fin 2) a := by
  let H := S * single (1 : Fin 2) a / single (0 : Fin 2) a
  have ha0 := single_ne_zero (0 : Fin 4) ha
  have hb3 := single_ne_zero (3 : Fin 4) hb
  have h01 : pair 0 1 (by decide) H =
      pair 2 3 (by decide) S * single (2 : Fin 4) b / single (3 : Fin 4) b := by
    have hh := h
    rw [Cocycle, hR, map_mul, map_mul, pair_single_zero, pair_single_one,
      pair_single_zero, pair_single_one] at hh
    simp only [H, map_div₀, map_mul, pair_single_zero, pair_single_one]
    field_simp
    linear_combination hh
  have hH : ∀ u : Fin 2, pderivFrac u H = 0 := by
    intro u
    have hu2 : pairEmb 0 1 (by decide) u ≠ 2 := by fin_cases u <;> decide
    have hu3 : pairEmb 0 1 (by decide) u ≠ 3 := by fin_cases u <;> decide
    have hd := congrArg (pderivFrac (pairEmb 0 1 (by decide) u)) h01
    have hz : pderivFrac (pairEmb 0 1 (by decide) u)
        (pair 2 3 (by decide) S * single (2 : Fin 4) b / single (3 : Fin 4) b) = 0 := by
      rw [pderivFrac_div, pderivFrac_mul,
        pderivFrac_pair_omitted 2 3 (by decide) hu2 hu3,
        pderivFrac_single_omitted hu2, pderivFrac_single_omitted hu3]
      simp
    rw [pderivFrac_pair, hz] at hd
    exact pair_injective 0 1 (by decide) (by simpa using hd)
  obtain ⟨k, hk⟩ := exists_const_of_derivatives_eq_zero hH
  have ha0' := single_ne_zero (0 : Fin 2) ha
  have ha1' := single_ne_zero (1 : Fin 2) ha
  have hk0 : k ≠ 0 := by
    intro h0
    have hH0 : H ≠ 0 := div_ne_zero (mul_ne_zero hS ha1') ha0'
    exact hH0 (by rw [hk, h0, map_zero])
  refine ⟨k, hk0, ?_⟩
  change S * single (1 : Fin 2) a / single (0 : Fin 2) a = _ at hk
  field_simp at hk ⊢
  linear_combination hk


/-- Once the second coefficient is normalized, the two one-variable factors have constant product. -/
theorem exists_constant_product_of_cocycle [CharZero K] {R S : RatF (Fin 2) K}
    (h : Cocycle R S) {a b : RatF (Fin 1) K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hR : R = single (0 : Fin 2) a * single (1 : Fin 2) b)
    {k : K} (hk : k ≠ 0)
    (hS : S = algebraMap K (RatF (Fin 2) K) k * single (0 : Fin 2) a / single (1 : Fin 2) a) :
    ∃ d : K, d ≠ 0 ∧ a * b = algebraMap K (RatF (Fin 1) K) d := by
  have ha0 := single_ne_zero (0 : Fin 4) ha
  have ha1 := single_ne_zero (1 : Fin 4) ha
  have ha3 := single_ne_zero (3 : Fin 4) ha
  have hk' : algebraMap K (RatF (Fin 4) K) k ≠ 0 := by
    intro h0
    exact hk ((algebraMap K (RatF (Fin 4) K)).injective (by simpa using h0))
  have heq : single (3 : Fin 4) (a * b) = single (2 : Fin 4) (a * b) := by
    have hh := h
    rw [Cocycle, hR, hS] at hh
    simp only [map_mul, map_div₀, pair_single_zero, pair_single_one, AlgHom.commutes] at hh
    have hl : (single (1 : Fin 4) a * single (3 : Fin 4) b) *
        (algebraMap K (RatF (Fin 4) K) k * single (0 : Fin 4) a / single (1 : Fin 4) a) =
        (algebraMap K (RatF (Fin 4) K) k * single (0 : Fin 4) a) * single (3 : Fin 4) b := by
      field_simp
    have hr : (algebraMap K (RatF (Fin 4) K) k * single (2 : Fin 4) a / single (3 : Fin 4) a) *
        (single (0 : Fin 4) a * single (2 : Fin 4) b) =
        (algebraMap K (RatF (Fin 4) K) k * single (0 : Fin 4) a) *
          (single (2 : Fin 4) a * single (2 : Fin 4) b / single (3 : Fin 4) a) := by ring
    rw [hl, hr] at hh
    have hh' := mul_left_cancel₀ (mul_ne_zero hk' ha0) hh
    field_simp at hh'
    simp only [map_mul]
    linear_combination hh'
  have hder : pderivFrac 0 (a * b) = 0 := by
    have hd := congrArg (pderivFrac 2) heq
    rw [pderivFrac_single_omitted (by decide), pderivFrac_single] at hd
    exact single_injective (2 : Fin 4) (by simpa using hd.symm)
  obtain ⟨d, hd⟩ := exists_const_of_derivatives_eq_zero (r := a * b) (by
    intro i; have hi : i = 0 := Subsingleton.elim _ _; simpa [hi] using hder)
  refine ⟨d, ?_, hd⟩
  intro h0
  exact mul_ne_zero ha hb (by rw [hd, h0, map_zero])

/-- A nonzero multiplicative path cocycle has a common one-variable ratio factor. -/
theorem exists_common_ratio_of_cocycle [CharZero K] {R S : RatF (Fin 2) K}
    (hR : R ≠ 0) (hS : S ≠ 0) (h : Cocycle R S) :
    ∃ a : RatF (Fin 1) K, ∃ kR kS : K, a ≠ 0 ∧ kR ≠ 0 ∧ kS ≠ 0 ∧
      R = algebraMap K (RatF (Fin 2) K) kR * single (0 : Fin 2) a / single (1 : Fin 2) a ∧
      S = algebraMap K (RatF (Fin 2) K) kS * single (0 : Fin 2) a / single (1 : Fin 2) a := by
  obtain ⟨a, b, ha, hb, hRab⟩ := exists_separated_of_cocycle hR hS h
  obtain ⟨kS, hkS, hSa⟩ := exists_normalized_second_of_cocycle hS h ha hb hRab
  obtain ⟨kR, hkR, hab⟩ := exists_constant_product_of_cocycle h ha hb hRab hkS hSa
  refine ⟨a, kR, kS, ha, hkR, hkS, ?_, hSa⟩
  have h1 := congrArg (single (1 : Fin 2)) hab
  simp only [map_mul, AlgHom.commutes] at h1
  have ha1 := single_ne_zero (1 : Fin 2) ha
  rw [hRab]
  field_simp
  linear_combination single (0 : Fin 2) a * h1


/-- If the second cocycle coefficient already uses a prescribed common factor, the first
coefficient uses that same factor. This supplies the middle coefficient in the cube argument. -/
theorem exists_ratio_of_cocycle_with_second [CharZero K] {R S : RatF (Fin 2) K}
    (hR : R ≠ 0) (h : Cocycle R S) {a : RatF (Fin 1) K} (ha : a ≠ 0)
    {k : K} (hk : k ≠ 0)
    (hS : S = algebraMap K (RatF (Fin 2) K) k * single (0 : Fin 2) a / single (1 : Fin 2) a) :
    ∃ d : K, d ≠ 0 ∧ R = algebraMap K (RatF (Fin 2) K) d *
      single (0 : Fin 2) a / single (1 : Fin 2) a := by
  let H := R * single (1 : Fin 2) a / single (0 : Fin 2) a
  have ha0 := single_ne_zero (0 : Fin 4) ha
  have ha1 := single_ne_zero (1 : Fin 4) ha
  have ha3 := single_ne_zero (3 : Fin 4) ha
  have hk' : algebraMap K (RatF (Fin 4) K) k ≠ 0 := by
    intro h0
    exact hk ((algebraMap K (RatF (Fin 4) K)).injective (by simpa using h0))
  have hsep : pair 1 3 (by decide) H = pair 0 2 (by decide) H := by
    have hh := h
    rw [Cocycle, hS] at hh
    simp only [map_div₀, map_mul, pair_single_zero, pair_single_one, AlgHom.commutes] at hh
    simp only [H, map_div₀, map_mul, pair_single_zero, pair_single_one]
    field_simp at hh ⊢
    linear_combination hh
  have hH : ∀ u : Fin 2, pderivFrac u H = 0 := by
    intro u
    have hu0 : pairEmb 1 3 (by decide) u ≠ 0 := by fin_cases u <;> decide
    have hu2 : pairEmb 1 3 (by decide) u ≠ 2 := by fin_cases u <;> decide
    have hd := congrArg (pderivFrac (pairEmb 1 3 (by decide) u)) hsep
    rw [pderivFrac_pair, pderivFrac_pair_omitted 0 2 (by decide) hu0 hu2] at hd
    exact pair_injective 1 3 (by decide) (by simpa using hd)
  obtain ⟨d, hd⟩ := exists_const_of_derivatives_eq_zero hH
  have ha0' := single_ne_zero (0 : Fin 2) ha
  have ha1' := single_ne_zero (1 : Fin 2) ha
  have hd0 : d ≠ 0 := by
    intro h0
    have hH0 : H ≠ 0 := div_ne_zero (mul_ne_zero hR ha1') ha0'
    exact hH0 (by rw [hd, h0, map_zero])
  refine ⟨d, hd0, ?_⟩
  change R * single (1 : Fin 2) a / single (0 : Fin 2) a = _ at hd
  field_simp at hd ⊢
  linear_combination hd

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotCocycle
