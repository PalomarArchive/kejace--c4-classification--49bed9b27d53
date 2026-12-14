module

public import IntegrableSystems.Classification.O2Direct.FourCubeRat
public import IntegrableSystems.Classification.O2Direct.MobiusOneForm
public import IntegrableSystems.Classification.CubeTypeParityPencil
public import IntegrableSystems.Classification.CubeTypeCornerReversal
public import IntegrableSystems.Classification.CubeTypeU0R2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# O2-PAR2 Foundation: Parity-Rank-2 Pencils on the 4-Cube

Algebraic foundation for the direct classification of irreducible, full-support, multi-affine
generic-agreement cube rules `P` of parity-flattening rank `≤ 2` (`ParityRankLE2 P`):
`P = A(X₀, X₄, X₅, X₆) * C(X₁, X₂, X₃, X₇) - B(X₀, X₄, X₅, X₆) * D(X₁, X₂, X₃, X₇)`.

Zero dependency on `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`, `CubeTypeO2Residual*`, or
`CubeTypeO2CommonMob`.

## Main contents

* `ParityPencilData P`: bundled witness `(A, B, C, D)` for `ParityRankLE2 P`.
* Nonvanishing and coprimality of `(A, B)` and `(C, D)` from `Irreducible P` and `P.vars = univ`.
* Rational pencils `Phi = A / B` and `Psi = D / C` in `RatF (Fin 8) K`, with all four partial
  derivatives nonzero on their respective parity slots.
* Nonvanishing of `aeval (cubeRestrict P c) B` and `aeval (cubeRestrict P c) C` on all 8 cubes
  of the 4-cube, giving the 8-cube parity split `phiCube = psiCube` and exact gradient formulas
  `gradP P c i = B(c) * C(c) * Φ_i(c)` (even `i`) and `gradP P c j = -B(c) * C(c) * Ψ_j(c)`
  (odd `j`).
* Corner reversal `revData` on `ParityPencilData`: exchanges `Φ` and `Ψ` cleanly via `revPoly`.
* `GL₂` pencil basis change `gl2Change`: applies any Möbius map simultaneously to `Φ` and `Ψ`.
* The `3 × 3` slot-0 Möbius differential matrix `omega0 d` (whose rank is the pivot rank
  `s₀(Φ) ∈ {1, 2, 3}`), with the exact algebraic trichotomy `s₀ = 3`, `s₀ = 2`, `s₀ = 1`.
* The `4 × 7` lower-cube Jacobian of `(φ₀, φ₁, φ₂, φ₃)` and its rank dichotomy `r₁ ∈ {3, 4}`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial
open ParityPencil CornerReversal

noncomputable section

variable {K : Type*} [Field K]

/-! ## 1. Bundled parity-rank-2 pencil data -/

/-- Bundled witness of `ParityRankLE2 P`: `P = A * C - B * D` with `A, B` multi-affine on
`evenSlots = {0, 4, 5, 6}` and `C, D` multi-affine on `oddSlots = {1, 2, 3, 7}`. -/
structure ParityPencilData (P : MvPolynomial (Fin 8) K) where
  A : MvPolynomial (Fin 8) K
  B : MvPolynomial (Fin 8) K
  C_p : MvPolynomial (Fin 8) K
  D : MvPolynomial (Fin 8) K
  hA_MA : PolyMA A
  hB_MA : PolyMA B
  hC_MA : PolyMA C_p
  hD_MA : PolyMA D
  hA_vars : A.vars ⊆ evenSlots
  hB_vars : B.vars ⊆ evenSlots
  hC_vars : C_p.vars ⊆ oddSlots
  hD_vars : D.vars ⊆ oddSlots
  hP_eq : P = A * C_p - B * D

/-- Extract `ParityPencilData P` from `ParityRankLE2 P`. -/
def ParityPencilData.ofParityRankLE2 {P : MvPolynomial (Fin 8) K} (h : ParityRankLE2 P) :
    ParityPencilData P :=
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2⟩

namespace ParityPencilData

variable {P : MvPolynomial (Fin 8) K}

/-- Corner reversal of `ParityPencilData P`, giving `ParityPencilData (revPoly P)` with
`Φ' = revPoly Ψ` and `Ψ' = revPoly Φ`. -/
def revData (d : ParityPencilData P) : ParityPencilData (revPoly P) where
  A := revPoly d.D
  B := revPoly d.C_p
  C_p := -revPoly d.B
  D := -revPoly d.A
  hA_MA := polyMA_revPoly d.hD_MA
  hB_MA := polyMA_revPoly d.hC_MA
  hC_MA := fun v ↦ by
    rw [show -revPoly d.B = C (-1 : K) * revPoly d.B by simp]
    exact (degreeOf_C_mul_le _ _ _).trans (polyMA_revPoly d.hB_MA v)
  hD_MA := fun v ↦ by
    rw [show -revPoly d.A = C (-1 : K) * revPoly d.A by simp]
    exact (degreeOf_C_mul_le _ _ _).trans (polyMA_revPoly d.hA_MA v)
  hA_vars := by
    intro v hv
    have h1 := d.hD_vars (mem_vars_revPoly.mp hv)
    fin_cases v <;> simp_all [evenSlots, oddSlots, Fin.rev]
  hB_vars := by
    intro v hv
    have h1 := d.hC_vars (mem_vars_revPoly.mp hv)
    fin_cases v <;> simp_all [evenSlots, oddSlots, Fin.rev]
  hC_vars := by
    intro v hv
    rw [vars_neg] at hv
    have h1 := d.hB_vars (mem_vars_revPoly.mp hv)
    fin_cases v <;> simp_all [evenSlots, oddSlots, Fin.rev]
  hD_vars := by
    intro v hv
    rw [vars_neg] at hv
    have h1 := d.hA_vars (mem_vars_revPoly.mp hv)
    fin_cases v <;> simp_all [evenSlots, oddSlots, Fin.rev]
  hP_eq := by
    have h := congrArg revPoly d.hP_eq
    simp only [revPoly, map_sub, map_mul] at h ⊢
    rw [h]; ring

/-- Simultaneous `GL₂` basis change of the two pencils: applies `(a, b; c, d)` to `Φ = A/B`
and `Ψ = D/C`, scaling `P` by `gdet (a, b, c, d) = a*d - b*c`. -/
def gl2Change (d : ParityPencilData P) (g : K × K × K × K) :
    ParityPencilData (C (gdet g) * P) where
  A := C g.1 * d.A + C g.2.1 * d.B
  B := C g.2.2.1 * d.A + C g.2.2.2 * d.B
  C_p := C g.2.2.2 * d.C_p + C g.2.2.1 * d.D
  D := C g.2.1 * d.C_p + C g.1 * d.D
  hA_MA := fun v ↦ (degreeOf_add_le v _ _).trans (max_le
    ((degreeOf_C_mul_le _ _ _).trans (d.hA_MA v)) ((degreeOf_C_mul_le _ _ _).trans (d.hB_MA v)))
  hB_MA := fun v ↦ (degreeOf_add_le v _ _).trans (max_le
    ((degreeOf_C_mul_le _ _ _).trans (d.hA_MA v)) ((degreeOf_C_mul_le _ _ _).trans (d.hB_MA v)))
  hC_MA := fun v ↦ (degreeOf_add_le v _ _).trans (max_le
    ((degreeOf_C_mul_le _ _ _).trans (d.hC_MA v)) ((degreeOf_C_mul_le _ _ _).trans (d.hD_MA v)))
  hD_MA := fun v ↦ (degreeOf_add_le v _ _).trans (max_le
    ((degreeOf_C_mul_le _ _ _).trans (d.hC_MA v)) ((degreeOf_C_mul_le _ _ _).trans (d.hD_MA v)))
  hA_vars := by
    classical
    refine (vars_add_subset _ _).trans (union_subset ?_ ?_)
    · exact ((vars_mul _ _).trans (union_subset (by simp) d.hA_vars))
    · exact ((vars_mul _ _).trans (union_subset (by simp) d.hB_vars))
  hB_vars := by
    classical
    refine (vars_add_subset _ _).trans (union_subset ?_ ?_)
    · exact ((vars_mul _ _).trans (union_subset (by simp) d.hA_vars))
    · exact ((vars_mul _ _).trans (union_subset (by simp) d.hB_vars))
  hC_vars := by
    classical
    refine (vars_add_subset _ _).trans (union_subset ?_ ?_)
    · exact ((vars_mul _ _).trans (union_subset (by simp) d.hC_vars))
    · exact ((vars_mul _ _).trans (union_subset (by simp) d.hD_vars))
  hD_vars := by
    classical
    refine (vars_add_subset _ _).trans (union_subset ?_ ?_)
    · exact ((vars_mul _ _).trans (union_subset (by simp) d.hC_vars))
    · exact ((vars_mul _ _).trans (union_subset (by simp) d.hD_vars))
  hP_eq := by
    conv_lhs => rw [d.hP_eq]
    rw [gdet, map_sub, map_mul, map_mul]
    ring

/-! ## 2. Nonvanishing, coprimality, and pencil partial derivatives -/

/-- A non-unit polynomial depending only on `evenSlots` cannot divide an irreducible full-support `P`. -/
theorem not_dvd_of_vars_subset_even (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    {F : MvPolynomial (Fin 8) K} (hF : F.vars ⊆ evenSlots) (hnu : ¬ IsUnit F) : ¬ (F ∣ P) := by
  rintro ⟨Q, hQ⟩
  rcases hirr.isUnit_or_isUnit hQ with hu | hu
  · exact hnu hu
  · have hQv := vars_eq_empty_of_isUnit hu
    have h1 : (1 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 1
    rw [hQ] at h1
    have hsub := vars_mul F Q h1
    rw [hQv, union_empty] at hsub
    exact absurd (hF hsub) (by decide)

/-- A non-unit polynomial depending only on `oddSlots` cannot divide an irreducible full-support `P`. -/
theorem not_dvd_of_vars_subset_odd (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    {F : MvPolynomial (Fin 8) K} (hF : F.vars ⊆ oddSlots) (hnu : ¬ IsUnit F) : ¬ (F ∣ P) := by
  rintro ⟨Q, hQ⟩
  rcases hirr.isUnit_or_isUnit hQ with hu | hu
  · exact hnu hu
  · have hQv := vars_eq_empty_of_isUnit hu
    have h0 : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
    rw [hQ] at h0
    have hsub := vars_mul F Q h0
    rw [hQv, union_empty] at hsub
    exact absurd (hF hsub) (by decide)

theorem A_ne_zero (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ) :
    d.A ≠ 0 := by
  intro h0
  have hP : P = (-d.B) * d.D := by
    conv_lhs => rw [d.hP_eq]
    rw [h0, zero_mul]; ring
  rcases hirr.isUnit_or_isUnit hP with hu | hu
  · have hBv := vars_eq_empty_of_isUnit hu
    have h0v : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
    rw [hP] at h0v
    have hsub := vars_mul (-d.B) d.D h0v
    rw [hBv, empty_union] at hsub
    exact absurd (d.hD_vars hsub) (by decide)
  · have hDv := vars_eq_empty_of_isUnit hu
    have h1v : (1 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 1
    rw [hP] at h1v
    have hsub := vars_mul (-d.B) d.D h1v
    rw [hDv, union_empty, vars_neg] at hsub
    exact absurd (d.hB_vars hsub) (by decide)

theorem B_ne_zero (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ) :
    d.B ≠ 0 := by
  intro h0
  have hP : P = d.A * d.C_p := by conv_lhs => rw [d.hP_eq]; rw [h0, zero_mul, sub_zero]
  rcases hirr.isUnit_or_isUnit hP with hu | hu
  · have hAv := vars_eq_empty_of_isUnit hu
    have h0v : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
    rw [hP] at h0v
    have hsub := vars_mul d.A d.C_p h0v
    rw [hAv, empty_union] at hsub
    exact absurd (d.hC_vars hsub) (by decide)
  · have hCv := vars_eq_empty_of_isUnit hu
    have h1v : (1 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 1
    rw [hP] at h1v
    have hsub := vars_mul d.A d.C_p h1v
    rw [hCv, union_empty] at hsub
    exact absurd (d.hA_vars hsub) (by decide)

theorem C_ne_zero (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ) :
    d.C_p ≠ 0 := by
  intro h0
  have hP : P = (-d.B) * d.D := by
    conv_lhs => rw [d.hP_eq]
    rw [h0, mul_zero]; ring
  rcases hirr.isUnit_or_isUnit hP with hu | hu
  · have hBv := vars_eq_empty_of_isUnit hu
    have h0v : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
    rw [hP] at h0v
    have hsub := vars_mul (-d.B) d.D h0v
    rw [hBv, empty_union] at hsub
    exact absurd (d.hD_vars hsub) (by decide)
  · have hDv := vars_eq_empty_of_isUnit hu
    have h1v : (1 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 1
    rw [hP] at h1v
    have hsub := vars_mul (-d.B) d.D h1v
    rw [hDv, union_empty, vars_neg] at hsub
    exact absurd (d.hB_vars hsub) (by decide)

theorem D_ne_zero (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ) :
    d.D ≠ 0 := by
  intro h0
  have hP : P = d.A * d.C_p := by conv_lhs => rw [d.hP_eq]; rw [h0, mul_zero, sub_zero]
  rcases hirr.isUnit_or_isUnit hP with hu | hu
  · have hAv := vars_eq_empty_of_isUnit hu
    have h0v : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
    rw [hP] at h0v
    have hsub := vars_mul d.A d.C_p h0v
    rw [hAv, empty_union] at hsub
    exact absurd (d.hC_vars hsub) (by decide)
  · have hCv := vars_eq_empty_of_isUnit hu
    have h1v : (1 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 1
    rw [hP] at h1v
    have hsub := vars_mul d.A d.C_p h1v
    rw [hCv, union_empty] at hsub
    exact absurd (d.hA_vars hsub) (by decide)

/-- Every common divisor of `A` and `B` is a unit. -/
theorem isRelPrime_A_B (d : ParityPencilData P) (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) : IsRelPrime d.A d.B := by
  intro g hga hgb
  by_contra hnu
  have hgP : g ∣ P := by rw [d.hP_eq]; exact dvd_sub (dvd_mul_of_dvd_left hga _) (dvd_mul_of_dvd_left hgb _)
  have hg_vars : g.vars ⊆ evenSlots := by
    obtain ⟨q, hq⟩ := hga
    have hg0 : g ≠ 0 := fun h0 ↦ d.A_ne_zero hirr hvars (by rw [hq, h0, zero_mul])
    have hq0 : q ≠ 0 := fun h0 ↦ d.A_ne_zero hirr hvars (by rw [hq, h0, mul_zero])
    intro v hv
    apply d.hA_vars
    rw [mem_vars_iff_degreeOf_ne_zero, hq, degreeOf_mul_eq_add hg0 hq0 v]
    have := mem_vars_iff_degreeOf_ne_zero.mp hv
    omega
  exact not_dvd_of_vars_subset_even hirr hvars hg_vars hnu hgP

/-- Every common divisor of `C_p` and `D` is a unit. -/
theorem isRelPrime_C_D (d : ParityPencilData P) (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) : IsRelPrime d.C_p d.D := by
  intro g hgc hgd
  by_contra hnu
  have hgP : g ∣ P := by rw [d.hP_eq]; exact dvd_sub (dvd_mul_of_dvd_right hgc _) (dvd_mul_of_dvd_right hgd _)
  have hg_vars : g.vars ⊆ oddSlots := by
    obtain ⟨q, hq⟩ := hgc
    have hg0 : g ≠ 0 := fun h0 ↦ d.C_ne_zero hirr hvars (by rw [hq, h0, zero_mul])
    have hq0 : q ≠ 0 := fun h0 ↦ d.C_ne_zero hirr hvars (by rw [hq, h0, mul_zero])
    intro v hv
    apply d.hC_vars
    rw [mem_vars_iff_degreeOf_ne_zero, hq, degreeOf_mul_eq_add hg0 hq0 v]
    have := mem_vars_iff_degreeOf_ne_zero.mp hv
    omega
  exact not_dvd_of_vars_subset_odd hirr hvars hg_vars hnu hgP

/-- The even rational pencil `Φ = A / B ∈ RatF (Fin 8) K`. -/
def Phi (d : ParityPencilData P) : RatF (Fin 8) K := toRat d.A / toRat d.B

/-- The odd rational pencil `Ψ = D / C ∈ RatF (Fin 8) K`. -/
def Psi (d : ParityPencilData P) : RatF (Fin 8) K := toRat d.D / toRat d.C_p

theorem pderivFrac_Phi_eq_zero_of_odd (d : ParityPencilData P) {j : Fin 8} (hj : j ∈ oddSlots) :
    pderivFrac j d.Phi = 0 := by
  have hje : j ∉ evenSlots := fun h ↦ disjoint_left.mp disjoint_evenSlots_oddSlots h hj
  rw [Phi, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat,
    pderiv_eq_zero_of_notMem_vars (fun h ↦ hje (d.hA_vars h)),
    pderiv_eq_zero_of_notMem_vars (fun h ↦ hje (d.hB_vars h))]
  simp

theorem pderivFrac_Psi_eq_zero_of_even (d : ParityPencilData P) {i : Fin 8} (hi : i ∈ evenSlots) :
    pderivFrac i d.Psi = 0 := by
  have hio : i ∉ oddSlots := fun h ↦ disjoint_left.mp disjoint_evenSlots_oddSlots hi h
  rw [Psi, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat,
    pderiv_eq_zero_of_notMem_vars (fun h ↦ hio (d.hD_vars h)),
    pderiv_eq_zero_of_notMem_vars (fun h ↦ hio (d.hC_vars h))]
  simp

/-- The Wronskian `W_i(A, B) = B * ∂_i A - A * ∂_i B` is nonzero for every even slot `i`. -/
theorem wronskian_even_ne_zero (d : ParityPencilData P) (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) {i : Fin 8} (hi : i ∈ evenSlots) :
    d.B * pderiv i d.A - d.A * pderiv i d.B ≠ 0 := by
  intro h0
  have heq : d.B * pderiv i d.A = d.A * pderiv i d.B := sub_eq_zero.mp h0
  -- If `B * A_i = A * B_i`, then since `IsRelPrime A B`, `A ∣ A_i` and `B ∣ B_i`;
  -- by degree in `X i` (`deg_i A_i = 0`, `deg_i B_i = 0`), if `A_i ≠ 0` then `deg_i A = 0`, contradiction!
  have hAi0 : pderiv i d.A = 0 := by
    by_contra hne
    have hAdvd : d.A ∣ pderiv i d.A :=
      (d.isRelPrime_A_B hirr hvars).dvd_of_dvd_mul_left ⟨pderiv i d.B, by rw [mul_comm, ← heq, mul_comm]⟩
    obtain ⟨q, hq⟩ := hAdvd
    have hq0 : q ≠ 0 := fun h ↦ hne (by rw [hq, h, mul_zero])
    have hdeg0 : (pderiv i d.A).degreeOf i = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (d.hA_MA i)))
    have hdegA : d.A.degreeOf i = 0 := by
      rw [hq, degreeOf_mul_eq_add (d.A_ne_zero hirr hvars) hq0 i] at hdeg0; omega
    have hni : i ∉ d.A.vars := fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp h hdegA
    exact hne (pderiv_eq_zero_of_notMem_vars hni)
  have hBi0 : pderiv i d.B = 0 := by
    rw [hAi0, mul_zero] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (d.A_ne_zero hirr hvars)
  have hiA : i ∉ d.A.vars := fun h ↦ by
    have h1 := degreeOf_eq_one_of_mem_vars d.hA_MA h
    have := eq_pderiv_mul_X_add_of_deg_le_one (d.hA_MA i)
    rw [hAi0, zero_mul, zero_add] at this
    exact notMem_vars_evalVarZero i d.A (this ▸ h)
  have hiB : i ∉ d.B.vars := fun h ↦ by
    have := eq_pderiv_mul_X_add_of_deg_le_one (d.hB_MA i)
    rw [hBi0, zero_mul, zero_add] at this
    exact notMem_vars_evalVarZero i d.B (this ▸ h)
  have hio : i ∉ oddSlots := fun h ↦ disjoint_left.mp disjoint_evenSlots_oddSlots hi h
  have hiP : i ∈ P.vars := by rw [hvars]; exact mem_univ i
  rw [d.hP_eq] at hiP
  rcases mem_union.mp (vars_sub_subset _ hiP) with h | h
  · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
    · exact hiA h1
    · exact hio (d.hC_vars h1)
  · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
    · exact hiB h1
    · exact hio (d.hD_vars h1)

/-- The Wronskian `W_j(C, D) = C * ∂_j D - D * ∂_j C` is nonzero for every odd slot `j`. -/
theorem wronskian_odd_ne_zero (d : ParityPencilData P) (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) {j : Fin 8} (hj : j ∈ oddSlots) :
    d.C_p * pderiv j d.D - d.D * pderiv j d.C_p ≠ 0 := by
  intro h0
  have heq : d.C_p * pderiv j d.D = d.D * pderiv j d.C_p := sub_eq_zero.mp h0
  have hDj0 : pderiv j d.D = 0 := by
    by_contra hne
    have hDdvd : d.D ∣ pderiv j d.D :=
      (d.isRelPrime_C_D hirr hvars).symm.dvd_of_dvd_mul_left ⟨pderiv j d.C_p, by rw [mul_comm, ← heq, mul_comm]⟩
    obtain ⟨q, hq⟩ := hDdvd
    have hq0 : q ≠ 0 := fun h ↦ hne (by rw [hq, h, mul_zero])
    have hdeg0 : (pderiv j d.D).degreeOf j = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (d.hD_MA j)))
    have hdegD : d.D.degreeOf j = 0 := by
      rw [hq, degreeOf_mul_eq_add (d.D_ne_zero hirr hvars) hq0 j] at hdeg0; omega
    have hnj : j ∉ d.D.vars := fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp h hdegD
    exact hne (pderiv_eq_zero_of_notMem_vars hnj)
  have hCj0 : pderiv j d.C_p = 0 := by
    rw [hDj0, mul_zero] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (d.D_ne_zero hirr hvars)
  have hjD : j ∉ d.D.vars := fun h ↦ by
    have := eq_pderiv_mul_X_add_of_deg_le_one (d.hD_MA j)
    rw [hDj0, zero_mul, zero_add] at this
    exact notMem_vars_evalVarZero j d.D (this ▸ h)
  have hjC : j ∉ d.C_p.vars := fun h ↦ by
    have := eq_pderiv_mul_X_add_of_deg_le_one (d.hC_MA j)
    rw [hCj0, zero_mul, zero_add] at this
    exact notMem_vars_evalVarZero j d.C_p (this ▸ h)
  have hje : j ∉ evenSlots := fun h ↦ disjoint_left.mp disjoint_evenSlots_oddSlots h hj
  have hjP : j ∈ P.vars := by rw [hvars]; exact mem_univ j
  rw [d.hP_eq] at hjP
  rcases mem_union.mp (vars_sub_subset _ hjP) with h | h
  · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
    · exact hje (d.hA_vars h1)
    · exact hjC h1
  · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
    · exact hje (d.hB_vars h1)
    · exact hjD h1

theorem pderivFrac_Phi_eq (d : ParityPencilData P) (i : Fin 8) :
    pderivFrac i d.Phi = toRat (d.B * pderiv i d.A - d.A * pderiv i d.B) / toRat d.B ^ 2 := by
  rw [Phi, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat, toRat_sub, toRat_mul, toRat_mul]
  ring

theorem pderivFrac_Psi_eq (d : ParityPencilData P) (j : Fin 8) :
    pderivFrac j d.Psi = toRat (d.C_p * pderiv j d.D - d.D * pderiv j d.C_p) / toRat d.C_p ^ 2 := by
  rw [Psi, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat, toRat_sub, toRat_mul, toRat_mul]
  ring

theorem pderivFrac_Phi_ne_zero (d : ParityPencilData P) (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) {i : Fin 8} (hi : i ∈ evenSlots) :
    pderivFrac i d.Phi ≠ 0 := by
  rw [d.pderivFrac_Phi_eq i]
  exact div_ne_zero (toRat_ne_zero_iff.mpr (d.wronskian_even_ne_zero hirr hvars hi))
    (pow_ne_zero 2 (toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)))

theorem pderivFrac_Psi_ne_zero (d : ParityPencilData P) (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) {j : Fin 8} (hj : j ∈ oddSlots) :
    pderivFrac j d.Psi ≠ 0 := by
  rw [d.pderivFrac_Psi_eq j]
  exact div_ne_zero (toRat_ne_zero_iff.mpr (d.wronskian_odd_ne_zero hirr hvars hj))
    (pow_ne_zero 2 (toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars)))

/-! ## 3. Nonvanishing and 8-cube parity split on `RatF (Fin 11) K` -/

/-- Any nonzero polynomial `F` with `7 ∉ F.vars` evaluates to a nonzero element of `RatF (Fin 11) K`
on EVERY cube `c : Fin 8` of the 4-cube! -/
theorem aeval_cubeRestrict_ne_zero_of_notMem_seven [Infinite K]
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8)
    {F : MvPolynomial (Fin 8) K} (hF0 : F ≠ 0) (hF7 : (7 : Fin 8) ∉ F.vars) :
    aeval (cubeRestrict P c) F ≠ 0 := by
  by_cases hc : c.val < 4
  · obtain ⟨ℓ, hce⟩ : ∃ ℓ : Fin 4, c = ⟨ℓ.val, by omega⟩ := ⟨⟨c.val, hc⟩, by ext; rfl⟩
    rw [hce]
    have heq : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) F = toRat (rename (faceMap ℓ) F) := by
      rw [toRat_rename]
      refine aeval_congr_vars fun v hv ↦ ?_
      exact cubeRestrict_lower_ne_seven P ℓ (fun h ↦ hF7 (h ▸ hv))
    rw [heq]
    refine toRat_ne_zero_iff.mpr fun h0 ↦ hF0 ?_
    -- `faceMap ℓ` is injective on `Fin 8 \ {7}`, so `rename (faceMap ℓ) F = 0 → F = 0`!
    have hinj : ∀ s₁ s₂ : Fin 8, s₁ ≠ 7 → s₂ ≠ 7 → faceMap ℓ s₁ = faceMap ℓ s₂ → s₁ = s₂ := by
      intro s₁ s₂ h1 h2 heq'
      fin_cases ℓ <;> fin_cases s₁ <;> fin_cases s₂ <;> simp_all [faceMap]
    -- Build a left inverse `g : Fin 11 → MvPolynomial (Fin 8) K` of `faceMap ℓ` on `{0..6}`!
    let g : Fin 11 → MvPolynomial (Fin 8) K := fun u ↦
      if h : ∃ s : Fin 8, s ≠ 7 ∧ faceMap ℓ s = u then X h.choose else 0
    have hcomp := congrArg (aeval g) h0
    rw [map_zero, aeval_rename] at hcomp
    have hid : aeval (g ∘ faceMap ℓ) F = F := by
      have h1 : aeval (g ∘ faceMap ℓ) F = aeval (X : Fin 8 → MvPolynomial (Fin 8) K) F := by
        refine aeval_congr_vars fun v hv ↦ ?_
        have hv7 : v ≠ 7 := fun h ↦ hF7 (h ▸ hv)
        have hex : ∃ s : Fin 8, s ≠ 7 ∧ faceMap ℓ s = faceMap ℓ v := ⟨v, hv7, rfl⟩
        simp only [comp_apply, g, dite_eq_left hex]
        exact congrArg X (hinj _ v hex.choose_spec.1 hv7 hex.choose_spec.2)
      rw [h1, aeval_X_left_apply]
    rwa [hid] at hcomp
  · obtain ⟨i, hce⟩ : ∃ i : Fin 4, c = ⟨4 + i.val, by omega⟩ :=
      ⟨⟨c.val - 4, by omega⟩, by ext; simp; omega⟩
    rw [hce]
    obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
    exact aeval_upper_ne_zero hirr hMA hvars hreg i hF0 hF7

theorem aeval_B_cubeRestrict_ne_zero [Infinite K] (d : ParityPencilData P)
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) :
    aeval (cubeRestrict P c) d.B ≠ 0 :=
  aeval_cubeRestrict_ne_zero_of_notMem_seven hirr hMA hvars hGA c (d.B_ne_zero hirr hvars)
    (fun h ↦ absurd (d.hB_vars h) (by decide))

theorem aeval_C_cubeRestrict_ne_zero [Infinite K] (d : ParityPencilData P)
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) :
    aeval (cubeRestrict P c) d.C_p ≠ 0 := by
  intro hC0
  have hP0 : aeval (cubeRestrict P c) (d.A * d.C_p - d.B * d.D) = 0 := by
    rw [← d.hP_eq]; exact aeval_cubeRestrict_eq_zero hMA hGA c
  rw [map_sub, map_mul, map_mul, hC0, mul_zero, zero_sub, neg_eq_zero] at hP0
  have hD0 : aeval (cubeRestrict P c) d.D = 0 :=
    (mul_eq_zero.mp hP0).resolve_left (d.aeval_B_cubeRestrict_ne_zero hirr hMA hvars hGA c)
  -- Then `aeval (cubeRestrict P c) (C * D_7 - D * C_7) = 0`, contradicting `7 ∉ (C * D_7 - D * C_7).vars`!
  have hW0 : aeval (cubeRestrict P c) (d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p) = 0 := by
    simp only [map_sub, map_mul, hC0, hD0, zero_mul, sub_zero]
  have hW_ne : d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p ≠ 0 :=
    d.wronskian_odd_ne_zero hirr hvars (by decide)
  have hW7 : (7 : Fin 8) ∉ (d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p).vars := by
    have hW_eq : d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p =
        evalVarZero 7 d.C_p * pderiv 7 d.D - evalVarZero 7 d.D * pderiv 7 d.C_p := by
      have hC := eq_pderiv_mul_X_add_of_deg_le_one (d.hC_MA 7)
      have hD := eq_pderiv_mul_X_add_of_deg_le_one (d.hD_MA 7)
      calc d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p
          = (pderiv 7 d.C_p * X 7 + evalVarZero 7 d.C_p) * pderiv 7 d.D -
            (pderiv 7 d.D * X 7 + evalVarZero 7 d.D) * pderiv 7 d.C_p := by rw [← hC, ← hD]
        _ = evalVarZero 7 d.C_p * pderiv 7 d.D - evalVarZero 7 d.D * pderiv 7 d.C_p := by ring
    rw [hW_eq]
    intro h7
    rcases mem_union.mp (vars_sub_subset _ h7) with h | h
    · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
      · exact notMem_vars_evalVarZero 7 d.C_p h1
      · exact notMem_vars_pderiv_of_deg_le_one (d.hD_MA 7) h1
    · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
      · exact notMem_vars_evalVarZero 7 d.D h1
      · exact notMem_vars_pderiv_of_deg_le_one (d.hC_MA 7) h1
  exact aeval_cubeRestrict_ne_zero_of_notMem_seven hirr hMA hvars hGA c hW_ne hW7 hW0

/-- The even pencil evaluated on cube `c`: `Φ(cubeRestrict P c) = A(c) / B(c) ∈ RatF (Fin 11) K`. -/
def phiCube (d : ParityPencilData P) (c : Fin 8) : RatF (Fin 11) K :=
  aeval (cubeRestrict P c) d.A / aeval (cubeRestrict P c) d.B

/-- The odd pencil evaluated on cube `c`: `Ψ(cubeRestrict P c) = D(c) / C(c) ∈ RatF (Fin 11) K`. -/
def psiCube (d : ParityPencilData P) (c : Fin 8) : RatF (Fin 11) K :=
  aeval (cubeRestrict P c) d.D / aeval (cubeRestrict P c) d.C_p

/-- **8-cube parity split identity**: on every cube `c : Fin 8`, `Φ(c) = Ψ(c)`. -/
theorem phiCube_eq_psiCube [Infinite K] (d : ParityPencilData P)
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) :
    d.phiCube c = d.psiCube c := by
  have hP0 : aeval (cubeRestrict P c) (d.A * d.C_p - d.B * d.D) = 0 := by
    rw [← d.hP_eq]; exact aeval_cubeRestrict_eq_zero hMA hGA c
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at hP0
  have hB := d.aeval_B_cubeRestrict_ne_zero hirr hMA hvars hGA c
  have hC := d.aeval_C_cubeRestrict_ne_zero hirr hMA hvars hGA c
  rw [phiCube, psiCube, div_eq_div_iff hB hC]
  linear_combination hP0

/-- Gradient formula at an even slot `i ∈ evenSlots`:
`gradP P c i = (C(c) / B(c)) * W_i(A, B)(c)`. -/
theorem gradP_eq_of_even [Infinite K] (d : ParityPencilData P)
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) {i : Fin 8} (hi : i ∈ evenSlots) :
    gradP P c i =
      (aeval (cubeRestrict P c) d.C_p / aeval (cubeRestrict P c) d.B) *
        aeval (cubeRestrict P c) (d.B * pderiv i d.A - d.A * pderiv i d.B) := by
  have hio : i ∉ oddSlots := fun h ↦ disjoint_left.mp disjoint_evenSlots_oddSlots hi h
  have hCi0 : pderiv i d.C_p = 0 := pderiv_eq_zero_of_notMem_vars fun h ↦ hio (d.hC_vars h)
  have hDi0 : pderiv i d.D = 0 := pderiv_eq_zero_of_notMem_vars fun h ↦ hio (d.hD_vars h)
  have hdp : pderiv i P = pderiv i d.A * d.C_p - pderiv i d.B * d.D := by
    have h := congrArg (pderiv i) d.hP_eq
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, hCi0, hDi0, mul_zero, zero_add] at h
    rw [h]; ring
  have hB := d.aeval_B_cubeRestrict_ne_zero hirr hMA hvars hGA c
  have hAC_BD : aeval (cubeRestrict P c) d.A * aeval (cubeRestrict P c) d.C_p =
      aeval (cubeRestrict P c) d.B * aeval (cubeRestrict P c) d.D := by
    have h0 : aeval (cubeRestrict P c) (d.A * d.C_p - d.B * d.D) = 0 := by
      rw [← d.hP_eq]; exact aeval_cubeRestrict_eq_zero hMA hGA c
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
    exact h0
  rw [gradP, hdp]
  simp only [map_sub, map_mul]
  field_simp
  linear_combination aeval (cubeRestrict P c) (pderiv i d.B) * hAC_BD

/-- Gradient formula at an odd slot `j ∈ oddSlots`:
`gradP P c j = -(B(c) / C(c)) * W_j(C, D)(c)`. -/
theorem gradP_eq_of_odd [Infinite K] (d : ParityPencilData P)
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) {j : Fin 8} (hj : j ∈ oddSlots) :
    gradP P c j =
      -(aeval (cubeRestrict P c) d.B / aeval (cubeRestrict P c) d.C_p) *
        aeval (cubeRestrict P c) (d.C_p * pderiv j d.D - d.D * pderiv j d.C_p) := by
  have hje : j ∉ evenSlots := fun h ↦ disjoint_left.mp disjoint_evenSlots_oddSlots h hj
  have hAj0 : pderiv j d.A = 0 := pderiv_eq_zero_of_notMem_vars fun h ↦ hje (d.hA_vars h)
  have hBj0 : pderiv j d.B = 0 := pderiv_eq_zero_of_notMem_vars fun h ↦ hje (d.hB_vars h)
  have hdp : pderiv j P = d.A * pderiv j d.C_p - d.B * pderiv j d.D := by
    have h := congrArg (pderiv j) d.hP_eq
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, hAj0, hBj0, mul_zero, add_zero] at h
    exact h
  have hC := d.aeval_C_cubeRestrict_ne_zero hirr hMA hvars hGA c
  have hAC_BD : aeval (cubeRestrict P c) d.A * aeval (cubeRestrict P c) d.C_p =
      aeval (cubeRestrict P c) d.B * aeval (cubeRestrict P c) d.D := by
    have h0 : aeval (cubeRestrict P c) (d.A * d.C_p - d.B * d.D) = 0 := by
      rw [← d.hP_eq]; exact aeval_cubeRestrict_eq_zero hMA hGA c
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
    exact h0
  rw [gradP, hdp]
  simp only [map_sub, map_mul]
  field_simp
  linear_combination aeval (cubeRestrict P c) (pderiv j d.C_p) * hAC_BD

/-! ## 4. The slot-0 Möbius differential matrix `Ω^{(0)}` and pivot rank `s₀(Φ) ∈ {1, 2, 3}` -/

/-- Slot-0 decomposition of `A` and `B`: `A = a₁ X₀ + a₀`, `B = b₁ X₀ + b₀`. -/
def a1 (d : ParityPencilData P) : MvPolynomial (Fin 8) K := pderiv 0 d.A
def a0 (d : ParityPencilData P) : MvPolynomial (Fin 8) K := evalVarZero 0 d.A
def b1 (d : ParityPencilData P) : MvPolynomial (Fin 8) K := pderiv 0 d.B
def b0 (d : ParityPencilData P) : MvPolynomial (Fin 8) K := evalVarZero 0 d.B

/-- The slot-0 Wronskian `Δ₀ = b₀ a₁ - a₀ b₁ = B A₀ - A B₀`, independent of `X₀`. -/
def delta0 (d : ParityPencilData P) : MvPolynomial (Fin 8) K :=
  d.b0 * d.a1 - d.a0 * d.b1

theorem delta0_eq_wronskian0 (d : ParityPencilData P) :
    d.delta0 = d.B * pderiv 0 d.A - d.A * pderiv 0 d.B := by
  have hA := eq_pderiv_mul_X_add_of_deg_le_one (d.hA_MA 0)
  have hB := eq_pderiv_mul_X_add_of_deg_le_one (d.hB_MA 0)
  symm
  calc d.B * pderiv 0 d.A - d.A * pderiv 0 d.B
      = (pderiv 0 d.B * X 0 + evalVarZero 0 d.B) * pderiv 0 d.A -
        (pderiv 0 d.A * X 0 + evalVarZero 0 d.A) * pderiv 0 d.B := by rw [← hA, ← hB]
    _ = d.delta0 := by rw [delta0, a1, a0, b1, b0]; ring

theorem delta0_ne_zero (d : ParityPencilData P) (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) : d.delta0 ≠ 0 := by
  rw [d.delta0_eq_wronskian0]
  exact d.wronskian_even_ne_zero hirr hvars (by decide)

theorem delta0_vars_subset (d : ParityPencilData P) : d.delta0.vars ⊆ {4, 5, 6} := by
  have hsub : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots → (0 : Fin 8) ∉ Q.vars →
      Q.vars ⊆ {4, 5, 6} := fun Q hQ h0 v hv ↦ by
    have hve := hQ hv
    have hv0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    fin_cases v <;> simp_all [evenSlots]
  have ha1 : d.a1.vars ⊆ {4, 5, 6} :=
    hsub _ ((vars_pderiv_subset 0 d.A).trans d.hA_vars) (notMem_vars_pderiv_of_deg_le_one (d.hA_MA 0))
  have ha0 : d.a0.vars ⊆ {4, 5, 6} :=
    hsub _ (fun v hv ↦ d.hA_vars (by
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
      simp only [a0, mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm with hm0
      · exact (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
      · exact absurd rfl hm)) (notMem_vars_evalVarZero 0 d.A)
  have hb1 : d.b1.vars ⊆ {4, 5, 6} :=
    hsub _ ((vars_pderiv_subset 0 d.B).trans d.hB_vars) (notMem_vars_pderiv_of_deg_le_one (d.hB_MA 0))
  have hb0 : d.b0.vars ⊆ {4, 5, 6} :=
    hsub _ (fun v hv ↦ d.hB_vars (by
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
      simp only [b0, mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm with hm0
      · exact (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
      · exact absurd rfl hm)) (notMem_vars_evalVarZero 0 d.B)
  classical
  refine Finset.Subset.trans (vars_sub_subset _) (union_subset ?_ ?_)
  · exact (vars_mul _ _).trans (union_subset hb0 ha1)
  · exact (vars_mul _ _).trans (union_subset ha0 hb1)

/-- The even-triple slot index `0 ↦ 4, 1 ↦ 5, 2 ↦ 6`. -/
def evenSlot3 : Fin 3 → Fin 8 := ![4, 5, 6]

/-- The quadratic numerator coefficients `q_{k,r}` (`r = 0, 1, 2`) of `B ∂_k A - A ∂_k B` as a
polynomial in `X₀` (with coefficients in `K[X₄, X₅, X₆]`):
`B ∂_k A - A ∂_k B = q_{k,0} + q_{k,1} X₀ + q_{k,2} X₀²`. -/
def wronskCoeff (d : ParityPencilData P) (r k : Fin 3) : MvPolynomial (Fin 8) K :=
  let s := evenSlot3 k
  match r with
  | 0 => d.b0 * pderiv s d.a0 - d.a0 * pderiv s d.b0
  | 1 => d.b1 * pderiv s d.a0 + d.b0 * pderiv s d.a1 -
         d.a1 * pderiv s d.b0 - d.a0 * pderiv s d.b1
  | 2 => d.b1 * pderiv s d.a1 - d.a1 * pderiv s d.b1

/-- Exact quadratic expansion of `B ∂_{evenSlot3 k} A - A ∂_{evenSlot3 k} B` in `X₀`. -/
theorem wronskian_even_quad (d : ParityPencilData P) (k : Fin 3) :
    d.B * pderiv (evenSlot3 k) d.A - d.A * pderiv (evenSlot3 k) d.B =
      d.wronskCoeff 0 k + d.wronskCoeff 1 k * X 0 + d.wronskCoeff 2 k * X 0 ^ 2 := by
  have hA := eq_pderiv_mul_X_add_of_deg_le_one (d.hA_MA 0)
  have hB := eq_pderiv_mul_X_add_of_deg_le_one (d.hB_MA 0)
  have hs0 : evenSlot3 k ≠ 0 := by fin_cases k <;> decide
  have hdA : pderiv (evenSlot3 k) d.A = pderiv (evenSlot3 k) d.a1 * X 0 + pderiv (evenSlot3 k) d.a0 := by
    have h := congrArg (pderiv (evenSlot3 k)) hA
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_of_ne hs0.symm,
      mul_zero] at h
    simp only [a1, a0]; rw [h]; ring
  have hdB : pderiv (evenSlot3 k) d.B = pderiv (evenSlot3 k) d.b1 * X 0 + pderiv (evenSlot3 k) d.b0 := by
    have h := congrArg (pderiv (evenSlot3 k)) hB
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_of_ne hs0.symm,
      mul_zero] at h
    simp only [b1, b0]; rw [h]; ring
  rw [hdA, hdB]
  calc d.B * (pderiv (evenSlot3 k) d.a1 * X 0 + pderiv (evenSlot3 k) d.a0) -
        d.A * (pderiv (evenSlot3 k) d.b1 * X 0 + pderiv (evenSlot3 k) d.b0)
      = (d.b1 * X 0 + d.b0) * (pderiv (evenSlot3 k) d.a1 * X 0 + pderiv (evenSlot3 k) d.a0) -
        (d.a1 * X 0 + d.a0) * (pderiv (evenSlot3 k) d.b1 * X 0 + pderiv (evenSlot3 k) d.b0) := by
        simp only [a1, a0, b1, b0]; rw [← hA, ← hB]
    _ = d.wronskCoeff 0 k + d.wronskCoeff 1 k * X 0 + d.wronskCoeff 2 k * X 0 ^ 2 := by
        simp only [wronskCoeff]; ring

/-- The `3 × 3` slot-0 Möbius differential matrix `Ω^{(0)} ∈ M₃(RatF (Fin 8) K)`:
`Ω^{(0)}_{r, k} = -q_{k, r} / Δ₀`, so
`-∂_{evenSlot3 k} Φ / ∂₀ Φ = Ω_{0,k} + Ω_{1,k} X₀ + Ω_{2,k} X₀²`. -/
def omega0 (d : ParityPencilData P) : Matrix (Fin 3) (Fin 3) (RatF (Fin 8) K) :=
  fun r k ↦ -toRat (d.wronskCoeff r k) / toRat d.delta0

/-- Exact ratio identity: `-∂_{evenSlot3 k} Φ / ∂₀ Φ = ∑_{r : Fin 3} Ω_{r, k} X₀^r`. -/
theorem neg_pderivFrac_Phi_div_zero (d : ParityPencilData P) (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (k : Fin 3) :
    -pderivFrac (evenSlot3 k) d.Phi / pderivFrac 0 d.Phi =
      d.omega0 0 k + d.omega0 1 k * toRat (X 0) + d.omega0 2 k * toRat (X 0) ^ 2 := by
  have hB0 : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
  have hD0 : toRat d.delta0 ≠ 0 := toRat_ne_zero_iff.mpr (d.delta0_ne_zero hirr hvars)
  rw [d.pderivFrac_Phi_eq (evenSlot3 k), d.pderivFrac_Phi_eq 0, ← d.delta0_eq_wronskian0,
    d.wronskian_even_quad k, omega0, omega0, omega0]
  simp only [toRat, map_add, map_mul, map_pow]
  field_simp
  ring

/-- Pivot rank 3: `det Ω^{(0)} ≠ 0`. -/
def IsPivotRank3 (d : ParityPencilData P) : Prop := (d.omega0).det ≠ 0

/-- Pivot rank 2: `det Ω^{(0)} = 0` and some `2 × 2` minor of `Ω^{(0)}` is nonzero. -/
def IsPivotRank2 (d : ParityPencilData P) : Prop :=
  (d.omega0).det = 0 ∧
    ∃ (r₁ r₂ k₁ k₂ : Fin 3),
      d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁ ≠ 0

/-- Pivot rank 1: all `2 × 2` minors of `Ω^{(0)}` vanish. -/
def IsPivotRank1 (d : ParityPencilData P) : Prop :=
  ∀ (r₁ r₂ k₁ k₂ : Fin 3),
    d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁ = 0

/-- **Exact pivot-rank trichotomy**: every `ParityPencilData` has `s₀ ∈ {1, 2, 3}`. -/
theorem pivotRank_trichotomy (d : ParityPencilData P) :
    d.IsPivotRank3 ∨ d.IsPivotRank2 ∨ d.IsPivotRank1 := by
  by_cases h3 : (d.omega0).det ≠ 0
  · exact Or.inl h3
  · push Not at h3
    by_cases h2 : ∃ (r₁ r₂ k₁ k₂ : Fin 3),
        d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁ ≠ 0
    · exact Or.inr (Or.inl ⟨h3, h2⟩)
    · push Not at h2
      exact Or.inr (Or.inr h2)

/-! ## 5. Lower-cube Jacobian rank `r₁ ∈ {3, 4}` and alternating pencils -/

/-- The 4 lower-cube rational functions `φ_ℓ(x₀, x₁₂, …, x₃₄) = Φ(lo_ℓ)` (`ℓ : Fin 4`) in
`RatF (Fin 11) K`. -/
def lowerPhi (d : ParityPencilData P) (ℓ : Fin 4) : RatF (Fin 11) K :=
  d.phiCube ⟨ℓ.val, by omega⟩

/-- The `4 × 7` lower-cube Jacobian matrix `J_lo` of `(φ₀, φ₁, φ₂, φ₃)` with respect to the
7 even coordinates `x₀, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄` (`u ∈ {0, 5, 6, 7, 8, 9, 10}`). -/
def evenCoord7 : Fin 7 → Fin 11 := ![0, 5, 6, 7, 8, 9, 10]

def lowerJac (d : ParityPencilData P) : Matrix (Fin 4) (Fin 7) (RatF (Fin 11) K) :=
  fun ℓ j ↦ pderivFrac (evenCoord7 j) (d.lowerPhi ℓ)

/-- `r₁ = 3`: the 4 rows of `lowerJac d` are linearly dependent over `RatF (Fin 11) K`. -/
def IsLowerRank3 (d : ParityPencilData P) : Prop :=
  ∃ lam : Fin 4 → RatF (Fin 11) K, (∃ ℓ, lam ℓ ≠ 0) ∧
    ∀ j : Fin 7, ∑ ℓ : Fin 4, lam ℓ * d.lowerJac ℓ j = 0

/-- `r₁ = 4`: the 4 rows of `lowerJac d` are linearly independent over `RatF (Fin 11) K`. -/
def IsLowerRank4 (d : ParityPencilData P) : Prop := ¬ d.IsLowerRank3

theorem lowerRank_dichotomy (d : ParityPencilData P) : d.IsLowerRank3 ∨ d.IsLowerRank4 :=
  em d.IsLowerRank3

end ParityPencilData

end

end IntegrableSystems.CubeType.O2Direct
