/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBOneSlot
public import IntegrableSystems.Classification.O2DirectPhase3.W2RootRigidBase
public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagBase

/-!
# Upper coefficients and rational gradients

These identities keep the polynomial upper coefficients visible when the
two-path relations are used at a coordinate slice (§10.3 and §10.6).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotUpperCoefficients

open Function Finset MvPolynomial O2Direct

noncomputable section

variable {K : Type*} [Field K]

/-- Product of the three lower slopes entering an upper cube. -/
def lowerProduct (P : MvPolynomial (Fin 8) K) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  ∏ k : Fin 3, lowerA (evalP P) (upperLow i k)

/-- The explicit denominator vector has the expected product. -/
theorem upperD_product (P : MvPolynomial (Fin 8) K) (i : Fin 4) :
    (∏ j : Fin 8, toRat (upperD (evalP P) 1 i j)) = toRat (lowerProduct P i) := by
  fin_cases i <;> simp [upperD, lowerProduct, upperLow, Fin.prod_univ_eight, Fin.prod_univ_three]

/-- Evaluating the upper slope clears exactly the three lower denominators. -/
theorem upperA_rat [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hreg : regPoly (evalP P) ≠ 0) (i : Fin 4) :
    toRat (upperA (evalP P) i) = toRat (lowerProduct P i) *
      gradP P ⟨4 + i.val, by omega⟩ 7 := by
  have hn : upperN (evalP P) 1 i = update (upperN (evalP P) 0 i) 7 1 := by
    ext j; fin_cases i <;> fin_cases j <;> simp [upperN]
  have hd : upperD (evalP P) 0 i = update (upperD (evalP P) 1 i) 7 0 := by
    ext j; fin_cases i <;> fin_cases j <;> simp [upperD]
  have hn0 : update (upperN (evalP P) 0 i) 7 0 = upperN (evalP P) 0 i := by
    apply update_eq_self_iff.mpr; fin_cases i <;> simp [upperN]
  have hd1 : update (upperD (evalP P) 1 i) 7 1 = upperD (evalP P) 1 i := by
    apply update_eq_self_iff.mpr; fin_cases i <;> simp [upperD]
  have hdne : ∀ j, upperD (evalP P) 1 i j ≠ 0 := by
    intro j; fin_cases i <;> fin_cases j <;> simp [upperD, lowerA_ne_zero_of_reg hreg]
  have hder : PolyMA (pderiv 7 P) := fun j ↦ (degreeOf_pderiv_le_self 7 j P).trans (hMA j)
  rw [upperA, hn, hd, homog_slot (hMA 7), hn0, hd1, one_mul, zero_mul, add_zero,
    homog_eq_prod_mul_aeval hder _ _ hdne, upperD_product]
  congr 1
  apply aeval_congr_vars
  intro j hj
  have hj7 : j ≠ 7 := fun he ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (he ▸ hj)
  fin_cases i <;> fin_cases j <;>
    simp_all [upperN, upperD, cubeRestrict, cubeVertex, solCoord]

/-- The upper constant coefficient has the same denominator product. -/
theorem upperB_rat [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hreg : regPoly (evalP P) ≠ 0) (i : Fin 4) :
    toRat (upperB (evalP P) i) = toRat (lowerProduct P i) *
      aeval (update (cubeRestrict P ⟨4 + i.val, by omega⟩) 7 0) P := by
  have hdne : ∀ j, upperD (evalP P) 1 i j ≠ 0 := by
    intro j; fin_cases i <;> fin_cases j <;> simp [upperD, lowerA_ne_zero_of_reg hreg]
  rw [upperB, homog_eq_prod_mul_aeval hMA _ _ hdne, upperD_product]
  congr 1
  congr 1
  ext j
  fin_cases i <;> fin_cases j <;> simp [upperN, upperD, cubeRestrict, cubeVertex, solCoord]

/-- A specialization that kills both upper coefficients gives the entire output pencil,
provided the three specialized lower denominators remain nonzero. -/
theorem specialize_pencil [Infinite K] {F : Type*} [Field F] [Algebra K F]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (i : Fin 4)
    (φ : MvPolynomial (Fin 11) K →ₐ[K] F)
    (hA : φ (upperA (evalP P) i) = 0) (hB : φ (upperB (evalP P) i) = 0)
    (hd : ∀ j : Fin 8, φ (upperD (evalP P) 1 i j) ≠ 0) (t : F) :
    aeval (update (fun j ↦ φ (upperN (evalP P) 0 i j) / φ (upperD (evalP P) 1 i j)) 7 t) P = 0 := by
  let n := φ ∘ upperN (evalP P) 0 i
  let d := φ ∘ upperD (evalP P) 1 i
  have h1 : homog (evalP P) (update n 7 1) (update d 7 0) = φ (upperA (evalP P) i) := by
    rw [upperA, map_homog_rr]
    congr 1 <;> ext j <;> fin_cases i <;> fin_cases j <;>
      simp [n, d, upperN, upperD]
  have h0 : homog (evalP P) (update n 7 0) (update d 7 1) = φ (upperB (evalP P) i) := by
    rw [upperB, map_homog_rr]
    congr 1 <;> ext j <;> fin_cases i <;> fin_cases j <;>
      simp [n, d, upperN, upperD]
  have hz : homog (evalP P) (update n 7 t) (update d 7 1) = 0 := by
    have he : homog (evalP P) (update n 7 t) (update d 7 1) =
        t * homog (evalP P) (update n 7 1) (update d 7 0) +
          homog (evalP P) (update n 7 0) (update d 7 1) := by
      rw [homog_slot (hMA 7), homog_slot (hMA 7) n d 1 0, homog_slot (hMA 7) n d 0 1]
      ring
    rw [he, h1, h0, hA, hB]
    ring
  have hd' : ∀ j, update d 7 1 j ≠ 0 := by
    intro j
    by_cases hj : j = 7
    · simp [hj]
    · simpa [hj, d] using hd j
  rw [homog_eq_prod_mul_field (evalP P) _ _ hd', homog_one_eq_aeval hMA] at hz
  have he := (mul_eq_zero.mp hz).resolve_left (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hd' j))
  convert he using 2
  ext j
  by_cases hj : j = 7
  · simp [hj]
  · simp [hj, n, d]

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotUpperCoefficients
