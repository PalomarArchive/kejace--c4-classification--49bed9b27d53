/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleMobiusIdentities
public import IntegrableSystems.Classification.O2DirectPhase3.MobiusAnnihilatorNormalForm
public import IntegrableSystems.Classification.O2DirectPhase3.DiagRootPermute
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotLowerPrivate

/-!
# Polynomial normal forms in the middle graph coordinates

A literal coefficient renaming transfers the existing algebraic normal
form from pairs04/37 to05/27. No cube-agreement hypothesis is renamed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.MiddleGraphRelabel
open Function Finset MvPolynomial O2Direct FaceLemmaAux DiagTypeAux
open O2ListLevelTwist ParityPencil MobiusGraphFactor TwoTermDeterminants
noncomputable section
variable {K : Type*} [Field K]

/-- Swap2 with3 and4 with5, fixing both endpoint slots0 and7. -/
def slots : Equiv.Perm (Fin 8) := (Equiv.swap 2 3).trans (Equiv.swap 4 5)

@[simp] theorem slots_apply (i : Fin 8) :
    slots i = (![0, 1, 3, 2, 5, 4, 6, 7] : Fin 8 → Fin 8) i := by
  fin_cases i <;> decide

/-- This coefficient renaming is involutive. -/
theorem rename_twice (P : MvPolynomial (Fin 8) K) : rename slots (rename slots P) = P := by
  rw [rename_rename]
  have he : (slots : Fin 8 → Fin 8) ∘ slots = id := by
    funext i
    fin_cases i <;> decide
  rw [he, rename_id]
  rfl

/-- Supported polynomials transport along the explicit finite slot map. -/
theorem vars_subset {P : MvPolynomial (Fin 8) K} {S T : Finset (Fin 8)}
    (hs : P.vars ⊆ S) (ht : ∀ i ∈ S, slots i ∈ T) : (rename slots P).vars ⊆ T := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp (vars_rename slots P hi)
  exact ht j (hs hj)

@[simp] theorem rename_graph (m : K × K × K × K) (i j : Fin 8) :
    rename slots (mobGraph m i j) = mobGraph m (slots i) (slots j) := by
  simp [mobGraph]

/-- The slot7 derivative commutes with the fixed-output renaming. -/
theorem rename_top (P : MvPolynomial (Fin 8) K) :
    rename slots (pderiv 7 P) = pderiv 7 (rename slots P) := by
  simpa only [slots_apply, Matrix.cons_val] using (pderiv_rename slots.injective 7 P).symm

/-- The zero-output coefficient commutes with the same renaming. -/
theorem rename_zero (P : MvPolynomial (Fin 8) K) :
    rename slots (evalVarZero 7 P) = evalVarZero 7 (rename slots P) := by
  simpa only [slots_apply, Matrix.cons_val] using
    (OneSlotLowerPrivate.rename_zero slots.injective P 7).symm

/-- The literal slot2 Mobius annihilator becomes the existing slot3 annihilator. -/
theorem rename_annihilator (P : MvPolynomial (Fin 8) K) (m : K × K × K × K) :
    rename slots (graphDen m 2 * evalVarZero 7 P + graphNum m 2 * pderiv 7 P) =
      MobiusNormalForm.annihilator (rename slots P) m := by
  simp [graphDen, graphNum, MobiusNormalForm.annihilator, MobiusNormalForm.numerator,
    MobiusNormalForm.denominator, rename_top, rename_zero]

/-- The middle annihilator gives supported polynomial coefficients on original slots. -/
theorem supported_normal_form [CharZero K] {P h : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {m : K × K × K × K} (hm : gdet m ≠ 0)
    (hh : h ≠ 0) (hs : h.vars ⊆ {0, 5})
    (h0 : (0 : Fin 8) ∈ h.vars) (h5 : (5 : Fin 8) ∈ h.vars)
    (hd : h ∣ graphDen m 2 * evalVarZero 7 P + graphNum m 2 * pderiv 7 P) :
    ∃ a G : MvPolynomial (Fin 8) K,
      P = a * mobGraph m 2 7 + h * G ∧
      a.vars ⊆ {0, 1, 3, 4, 5, 6} ∧ G.vars ⊆ {1, 2, 3, 4, 6, 7} ∧
      PolyMA a ∧ PolyMA G := by
  have hh' : rename slots h ≠ 0 :=
    fun hz ↦ hh (rename_injective slots slots.injective (by simpa only [map_zero] using hz))
  have hs' : (rename slots h).vars ⊆ {0, 4} := vars_subset hs (by decide)
  have h0' : (0 : Fin 8) ∈ (rename slots h).vars := by
    rw [vars_rename_inj slots.injective]
    exact mem_image.mpr ⟨0, h0, rfl⟩
  have h4' : (4 : Fin 8) ∈ (rename slots h).vars := by
    rw [vars_rename_inj slots.injective]
    exact mem_image.mpr ⟨5, h5, rfl⟩
  have hd' : rename slots h ∣ MobiusNormalForm.annihilator (rename slots P) m := by
    rw [← rename_annihilator]
    exact map_dvd (rename slots) hd
  obtain ⟨a, G, he, has, hGs, ham, hGm⟩ := MobiusNormalForm.supported_normal_form
    (DiagRootPermute.polyMA_rename slots hMA) hm hh' hs' h0' h4' hd'
  refine ⟨rename slots a, rename slots G, ?_, vars_subset has (by decide),
    vars_subset hGs (by decide), DiagRootPermute.polyMA_rename slots ham,
    DiagRootPermute.polyMA_rename slots hGm⟩
  have he' := congrArg (rename slots) he
  simpa only [map_add, map_mul, rename_twice, rename_graph, slots_apply, Matrix.cons_val] using he'

end
end IntegrableSystems.CubeType.O2DirectPhase3.MiddleGraphRelabel
