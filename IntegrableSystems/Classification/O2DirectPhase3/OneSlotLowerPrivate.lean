/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotQuadraticCancellation

/-!
# Private projective preimages on actual lower cubes

Transfer of reviewed Lemma 10.3 from an irreducible affine pencil to the
actual lower-face coordinate embeddings, preserving every root condition.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotLowerPrivate

open Function Finset MvPolynomial O2Direct
open OneSlotQuadratics OneSlotProjectiveFibres OneSlotQuadraticRootFactors
open OneSlotPrivateRootPair OneSlotQuadraticCancellation OneSlotSeparatedProducts

noncomputable section

variable {K : Type*} [Field K]

section Rename
variable {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] {f : σ → τ}

/-- Constant coordinate evaluation commutes with an injective renaming. -/
theorem rename_update (hf : Injective f) (P : MvPolynomial σ K) (t : σ) (e : K) :
    aeval (Function.update X (f t) (C e)) (rename f P) =
      rename f (aeval (Function.update X t (C e)) P) := by
  have he : (aeval (Function.update X (f t) (C e))).comp (rename f) =
      (rename f).comp (aeval (Function.update X t (C e))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, rename_X, aeval_X]
    by_cases hi : i = t
    · subst i; simp
    · simp [Function.update_of_ne hi, Function.update_of_ne (hf.ne hi)]
  exact AlgHom.congr_fun he P

/-- The zero-coordinate coefficient commutes with an injective renaming. -/
theorem rename_zero (hf : Injective f) (P : MvPolynomial σ K) (t : σ) :
    evalVarZero (f t) (rename f P) = rename f (evalVarZero t P) := by
  simpa only [C_0, evalVarZero] using rename_update hf P t 0

/-- Both finite and infinite projective root conditions survive and reflect injective renaming. -/
theorem rootAt_rename_iff (hf : Injective f) (P : MvPolynomial σ K) (t : σ) (e : Option K) :
    RootAt (rename f P) (f t) e ↔ RootAt P t e := by
  cases e with
  | none =>
    change pderiv (f t) (rename f P) = 0 ↔ pderiv t P = 0
    rw [← rename_pderiv_of_injective hf]
    exact ⟨fun h ↦ rename_injective f hf (by simpa using h), fun h ↦ by rw [h, map_zero]⟩
  | some e =>
    change aeval (Function.update X (f t) (C e)) (rename f P) = 0 ↔
      aeval (Function.update X t (C e)) P = 0
    rw [rename_update hf]
    exact ⟨fun h ↦ rename_injective f hf (by simpa using h), fun h ↦ by rw [h, map_zero]⟩

/-- Projective output fibres commute with the lower-face renaming. -/
theorem linear_rename (hf : Injective f) (P : MvPolynomial σ K) (o : σ) (u : Option K) :
    OneSlotQuadraticRootFactors.linear (pderiv (f o) (rename f P)) (evalVarZero (f o) (rename f P)) u =
      rename f (OneSlotQuadraticRootFactors.linear (pderiv o P) (evalVarZero o P) u) := by
  cases u <;> simp [OneSlotQuadraticRootFactors.linear, rename_zero hf,
    ← rename_pderiv_of_injective hf]

/-- An active coordinate remains active under an injective renaming. -/
theorem mem_vars_rename_of_mem (hf : Injective f) {P : MvPolynomial σ K} {t : σ}
    (ht : t ∈ P.vars) : f t ∈ (rename f P).vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_rename_of_injective hf]
  exact mem_vars_iff_degreeOf_ne_zero.mp ht

end Rename

/-- The input slots of the first lower cube absent from the second lower cube. -/
def privateSlots (l m : Fin 4) : Finset (Fin 8) :=
  (univ.erase 7).filter fun s ↦ faceMap l s ∉ (univ.erase 7).image (faceMap m)

/-- The solve of the renamed polynomial is precisely the actual lower solve. -/
theorem renamed_solve [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (l : Fin 4) :
    -toRat (evalVarZero (faceMap l 7) (rename (faceMap l) P)) /
        toRat (pderiv (faceMap l 7) (rename (faceMap l) P)) =
      solCoord P ⟨11 + l.val, by omega⟩ := by
  rw [rename_zero (faceMap_injective l), ← rename_pderiv_of_injective (faceMap_injective l),
    ← lowerB_eq_rename hMA l, ← lowerA_eq_rename hMA l, solCoord_lower]

/-- A quadratic ratio on the second lower cube has zero derivative in every private coordinate of the first. -/
theorem other_ratio_private_derivative [Infinite K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hreg : regPoly (evalP P) ≠ 0) (l m : Fin 4)
    {s : Fin 8} (hs : s ∈ privateSlots l m) (q q' : Quad K) :
    pderivFrac (faceMap l s)
      (form q (solCoord P ⟨11 + m.val, by omega⟩) /
        form q' (solCoord P ⟨11 + m.val, by omega⟩)) = 0 := by
  have hprivate := (mem_filter.mp hs).2
  have hd : pderivFrac (faceMap l s) (solCoord P ⟨11 + m.val, by omega⟩) = 0 := by
    apply pderivFrac_solCoord_lower_eq_zero hreg
    intro t ht he
    exact hprivate (mem_image.mpr ⟨t, by simp [ht], he⟩)
  simp only [pderivFrac_div, form, pow_two, pderivFrac_add, pderivFrac_mul,
    pderivFrac_C, hd, zero_mul, mul_zero, zero_add, sub_zero, zero_div]

/-- The private-coordinate zero/pole consequence for two actual lower solves. -/
theorem lower_private_preimages [Infinite K] [CharZero K] [IsAlgClosed K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hreg : regPoly (evalP P) ≠ 0) (l m : Fin 4)
    {q q' r r' : Quad K} (hq : poly q ≠ 0) (hq' : poly q' ≠ 0)
    (hr : poly r ≠ 0) (hr' : poly r' ≠ 0)
    (hnc : ¬ ∃ a : K, poly q = C a * poly q')
    (hs : Separated
      ((form q (solCoord P ⟨11 + l.val, by omega⟩) / form q' (solCoord P ⟨11 + l.val, by omega⟩)) *
       (form r (solCoord P ⟨11 + m.val, by omega⟩) / form r' (solCoord P ⟨11 + m.val, by omega⟩)))) :
    ∃ a b : Option K, a ≠ b ∧ ∀ s ∈ privateSlots l m, ∃ e f : Option K, e ≠ f ∧
      RootAt (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) a) s e ∧
      RootAt (OneSlotQuadraticRootFactors.linear (pderiv 7 P) (evalVarZero 7 P) b) s f := by
  let Q := rename (faceMap l) P
  let T := (privateSlots l m).image (faceMap l)
  have hQ : Irreducible Q := (FaceLemmaAux.prime_rename_of_injective (faceMap_injective l) hirr.prime).irreducible
  have hQdeg : Q.degreeOf (faceMap l 7) ≤ 1 := by
    simpa only [Q, degreeOf_rename_of_injective (faceMap_injective l)] using hMA 7
  have hQvar : faceMap l 7 ∈ Q.vars := mem_vars_rename_of_mem (faceMap_injective l)
    (by rw [hvars]; exact mem_univ 7)
  have hT : ∀ t ∈ T, Q.degreeOf t ≤ 1 ∧ t ∈ Q.vars ∧ t ≠ faceMap l 7 := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    have hs7 : s ≠ 7 := (mem_erase.mp (mem_filter.mp hs).1).1
    refine ⟨?_, mem_vars_rename_of_mem (faceMap_injective l) (by rw [hvars]; exact mem_univ s),
      (faceMap_injective l).ne hs7⟩
    simpa only [Q, degreeOf_rename_of_injective (faceMap_injective l)] using hMA s
  let H := form r (solCoord P ⟨11 + m.val, by omega⟩) / form r' (solCoord P ⟨11 + m.val, by omega⟩)
  have hH : H ≠ 0 := div_ne_zero (form_lower_ne_zero hirr hMA hvars hreg m hr)
    (form_lower_ne_zero hirr hMA hvars hreg m hr')
  have hHt : ∀ t ∈ T, pderivFrac t H = 0 := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    exact other_ratio_private_derivative hreg l m hs r r'
  have hsQ : Separated (form q (-toRat (evalVarZero (faceMap l 7) Q) / toRat (pderiv (faceMap l 7) Q)) /
      form q' (-toRat (evalVarZero (faceMap l 7) Q) / toRat (pderiv (faceMap l 7) Q)) * H) := by
    simpa only [Q, renamed_solve hMA] using hs
  obtain ⟨a, b, hab, habroot⟩ := quadratic_private_preimages hQ hQdeg hQvar T hT hq hq' hnc hH hHt hsQ
  refine ⟨a, b, hab, ?_⟩
  intro s hs
  obtain ⟨e, f, hef, he, hf⟩ := habroot (faceMap l s) (mem_image.mpr ⟨s, hs, rfl⟩)
  simp only [Q, linear_rename (faceMap_injective l), rootAt_rename_iff (faceMap_injective l)] at he hf
  exact ⟨e, f, hef, he, hf⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotLowerPrivate
