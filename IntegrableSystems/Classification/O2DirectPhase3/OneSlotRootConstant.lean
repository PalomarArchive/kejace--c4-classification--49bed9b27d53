/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPoleTransfer

/-!
# The common output root is constant

Step 1 of the additive argument in dossier §10.7. The transferred root first
loses its third base variable. Its two remaining cube evaluations then agree
on bases with independent coordinates, forcing every derivative to vanish.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotRootConstant

open Function Finset MvPolynomial O2Direct OneSlotNormalized OneSlotAdditiveForm
open OneSlotAdditiveCube OneSlotPoleTools OneSlotAdditivePole OneSlotPoleTransfer
open OneSlotRational (atCube atCube_injective baseEmb pderivFrac_atCube pderivFrac_atCube_omitted)

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Comparing two base evaluations removes a coordinate that occurs only on one side. -/
theorem derivative_zero_of_atCube_eq {r : RatF (Fin 4) K} {c e : Fin 8} (i : Fin 4)
    (hi : ∀ j, baseOnCube e j ≠ baseOnCube c i) (h : atCube c r = atCube e r) :
    pderivFrac i r = 0 := by
  have hd := congrArg (pderivFrac (baseOnCube c i)) h
  rw [pderivFrac_atCube, pderivFrac_atCube_omitted e hi] at hd
  exact atCube_injective c (by simpa using hd)

omit [CharZero K] in
/-- The specialized fourth upper base does not involve `x₁₃`. -/
theorem rightBase_omits_six (F : MvPolynomial (Fin 4) K)
    (A : Fin 3 → MvPolynomial (Fin 4) K) (i : Fin 4) :
    pderivFrac 6 (rightBase F A i) = 0 := by
  have hp : pderivFrac 6 (pole F A 1) = 0 :=
    pderivFrac_pole_omitted F A (by decide) (by decide) (by decide)
  fin_cases i <;> simp [rightBase, pderivFrac_X, hp]

/-- The pole-transfer identity by itself forces its rational base function to be constant. -/
theorem constant_of_transfer (F : MvPolynomial (Fin 4) K)
    {A : Fin 3 → MvPolynomial (Fin 4) K} (hA0 : A 0 ≠ 0) (hA2 : A 2 ≠ 0)
    {r : RatF (Fin 4) K}
    (h : atCube 4 r = ratEval (rightBase F A) (rightBase_injective F hA0 hA2) r) :
    ∃ c : K, r = algebraMap K (RatF (Fin 4) K) c := by
  have h2 : pderivFrac 2 r = 0 := by
    have hd := congrArg (pderivFrac (baseOnCube 4 2)) h
    rw [pderivFrac_atCube] at hd
    have hz := pderivFrac_ratEval_omitted (rightBase F A) (rightBase_injective F hA0 hA2)
      (rightBase_omits_six F A) r
    change pderivFrac 6 _ = 0 at hz
    change atCube 4 (pderivFrac 2 r) = pderivFrac 6 _ at hd
    rw [hz] at hd
    exact atCube_injective 4 (by simpa using hd)
  have he : ratEval (rightBase F A) (rightBase_injective F hA0 hA2) r = atCube 7 r := by
    have hsupport : ∀ i : Fin 4, i ∉ univ.erase 2 → pderivFrac i r = 0 := by
      intro i hi
      have heq : i = 2 := by simpa using hi
      rw [heq]
      exact h2
    have hcoords : ∀ i ∈ (univ.erase 2 : Finset (Fin 4)),
        rightBase F A i = toRat (X (baseEmb 7 i)) := by
      intro i hi
      fin_cases i <;> simp_all [rightBase, baseEmb, baseOnCube]
    exact (ratEval_eq_of_derivatives_eq_zero (rightBase F A)
      (fun i ↦ toRat (X (baseEmb 7 i))) (rightBase_injective F hA0 hA2)
      (aeval_coordinates_injective (baseEmb 7)) (univ.erase 2) hsupport hcoords).trans
        (ratEval_coordinates (baseEmb 7) r)
  have h47 : atCube 4 r = atCube 7 r := h.trans he
  apply RationalSupport.exists_const_of_derivatives_eq_zero
  intro i
  fin_cases i
  · exact derivative_zero_of_atCube_eq 0 (by decide) h47
  · exact derivative_zero_of_atCube_eq 1 (by decide) h47
  · exact h2
  · exact derivative_zero_of_atCube_eq 3 (by decide) h47.symm

/-- In the output-dependent case, actual generic agreement makes the common root a field constant. -/
theorem common_root_constant [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {F1 F0 : MvPolynomial (Fin 4) K}
    {A B : Fin 3 → MvPolynomial (Fin 4) K} (hform : P = OneSlotAdditiveForm.rule F1 F0 A B)
    (hpar : ∀ i j, A i * B j = A j * B i) (hA : ∀ i, A i ≠ 0) :
    ∃ c : K, ∀ i, B i = -C c * A i := by
  have h := root_transfer hirr hMA hvars hGA hform hpar hA
  rw [common_root hpar hA 1 0] at h
  obtain ⟨c, hc⟩ := constant_of_transfer F1 (hA 0) (hA 2) h
  refine ⟨c, fun i ↦ ?_⟩
  have hi : -toRat (B i) / toRat (A i) = algebraMap K (RatF (Fin 4) K) c :=
    (common_root hpar hA i 0).trans hc
  have hn := toRat_ne_zero_iff.mpr (hA i)
  apply toRat_injective
  simp only [map_mul, map_neg]
  have he := (div_eq_iff hn).mp hi
  change -toRat (B i) = toRat (C c) * toRat (A i) at he
  linear_combination -he

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotRootConstant
