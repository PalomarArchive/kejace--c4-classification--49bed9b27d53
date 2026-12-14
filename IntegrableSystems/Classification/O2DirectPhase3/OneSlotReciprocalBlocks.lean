/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotMultiplicativeSupport
public import IntegrableSystems.Classification.CubeTypeHomogeneousReciprocalEquiv

/-!
# Coefficient blocks under common inversion

Full squarefree reciprocity complements every support bit. The two output
coefficient blocks on X5 = 0 therefore become the blocks at X5 = infinity.
This is the coordinate algebra for the inversion step of §10.6.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotReciprocalBlocks

open Function Finset MvPolynomial O2Direct
open OneSlotMultiplicativeSupport Multiaffine

noncomputable section

variable {K : Type*} [Field K]

/-- Select the two bits at slots 5 and 7. -/
def block (P : MvPolynomial (Fin 8) K) (b5 b7 : Bool) : MvPolynomial (Fin 8) K :=
  bitCoeff 5 b5 (bitCoeff 7 b7 P)

/-- A prescribed two-bit support block is absent. -/
def BlockZero (P : MvPolynomial (Fin 8) K) (b5 b7 : Bool) : Prop :=
  ∀ S : Finset (Fin 8), (5 ∈ S ↔ b5 = true) → (7 ∈ S ↔ b7 = true) → recover P S = 0

private theorem recover_zero_of_notMem {P : MvPolynomial (Fin 8) K} {j : Fin 8}
    (hj : j ∉ P.vars) {S : Finset (Fin 8)} (hs : j ∈ S) : recover P S = 0 := by
  by_contra hc
  apply hj
  exact (mem_vars_iff_mem_support j).mpr ⟨squarefreeExponent S, mem_support_iff.mpr hc,
    by rw [squarefreeExponent_support]; exact hs⟩

/-- Extracting a coordinate bit selects exactly the corresponding squarefree coefficient. -/
theorem recover_bitCoeff {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (j : Fin 8) (b : Bool) (S : Finset (Fin 8)) :
    recover (bitCoeff j b P) S =
      if j ∈ S then 0 else if b then recover P (insert j S) else recover P S := by
  classical
  cases b
  · simp only [bitCoeff, Bool.false_eq_true, ite_false, recover, coeff_evalVarZero]
    by_cases hj : j ∈ S <;> simp [squarefreeExponent, hj]
  · by_cases hj : j ∈ S
    · simp only [hj, ite_true]
      exact recover_zero_of_notMem (notMem_vars_pderiv_of_deg_le_one (hMA j)) hj
    · have he : squarefreeExponent S + Finsupp.single j 1 = squarefreeExponent (insert j S) := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [squarefreeExponent, hj]
        · simp [squarefreeExponent, hk]
      simp only [bitCoeff, ite_true, hj, ite_false, recover, coeff_pderiv, he]
      simp [squarefreeExponent, hj]

/-- Taking a coefficient block preserves multi-affinity. -/
theorem polyMA_block {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (b5 b7 : Bool) :
    PolyMA (block P b5 b7) := polyMA_bitCoeff (polyMA_bitCoeff hMA 7 b7) 5 b5

/-- The block polynomial and the support-block condition are equivalent. -/
theorem block_eq_zero_iff {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (b5 b7 : Bool) :
    block P b5 b7 = 0 ↔ BlockZero P b5 b7 := by
  classical
  constructor
  · intro hz S h5 h7
    have h := congrArg (fun Q ↦ recover Q ((S.erase 5).erase 7)) hz
    have hz0 : recover (0 : MvPolynomial (Fin 8) K) ((S.erase 5).erase 7) = 0 := by simp [recover]
    simp only [block, recover_bitCoeff (polyMA_bitCoeff hMA 7 b7),
      recover_bitCoeff hMA, hz0] at h
    cases b5 <;> cases b7 <;> simp_all
    have hs : insert 7 (insert 5 ((S.erase 5).erase 7)) = S := by
      ext k
      by_cases hk5 : k = 5 <;> by_cases hk7 : k = 7 <;> simp_all
    simpa only [hs] using h
  · intro hz
    have hc : recover (block P b5 b7) = fun _ ↦ 0 := by
      funext S
      simp only [block, recover_bitCoeff (polyMA_bitCoeff hMA 7 b7)]
      by_cases h5 : (5 : Fin 8) ∈ S
      · simp [h5]
      · simp only [h5, ite_false]
        cases b5 <;> cases b7 <;>
          simp only [Bool.false_eq_true, ite_false, ite_true, recover_bitCoeff hMA]
        all_goals by_cases h7 : (7 : Fin 8) ∈ S
        all_goals simp only [Finset.mem_insert, show (7 : Fin 8) ≠ 5 by decide,
          false_or, h7, ite_true, ite_false]
        all_goals apply hz <;> simp_all
    rw [← polynomial_recover (block P b5 b7) (polyMA_block hMA b5 b7), hc]
    simp [polynomial]

/-- Common inversion complements both support bits. -/
theorem blockZero_inversion {P : MvPolynomial (Fin 8) K} {b5 b7 : Bool}
    (h : BlockZero (cubePull P (fun _ ↦ (0, 1, 1, 0))) b5 b7) : BlockZero P (!b5) (!b7) := by
  intro S h5 h7
  have hs5 : 5 ∈ Sᶜ ↔ b5 = true := by cases b5 <;> simp_all
  have hs7 : 7 ∈ Sᶜ ↔ b7 = true := by cases b7 <;> simp_all
  have he := h Sᶜ hs5 hs7
  rw [cubePull_inversion_eq_faceRecip, recover_faceRecip] at he
  simpa using he

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotReciprocalBlocks
