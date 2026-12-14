/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagTypeAlg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Jacobian arguments over an explicitly generated coefficient field

A derivation that kills a set kills its generated intermediate field.
It can therefore be regarded as a derivation over that field, so the
existing triangular Jacobian criterion proves relative independence.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DerivationAdjoin

open MvPolynomial
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Killing the generators suffices to kill their generated field. -/
theorem zero_on_adjoin (D : Derivation K L L) {s : Set L}
    (hs : ∀ x ∈ s, D x = 0) {x : L}
    (hx : x ∈ IntermediateField.adjoin K s) : D x = 0 := by
  refine IntermediateField.adjoin_induction K (motive := fun x _ ↦ D x = 0)
    hs (fun x ↦ D.map_algebraMap x) ?_ ?_ ?_ hx
  · intro x y _ _ hx' hy'
    simp only [map_add, hx', hy', add_zero]
  · intro x _ hx'
    simp only [Derivation.leibniz_inv, hx', smul_zero]
  · intro x y _ _ hx' hy'
    simp only [Derivation.leibniz, hx', hy', smul_zero, add_zero]

/-- Regard a derivation as linear over an intermediate field that it kills. -/
def overField (D : Derivation K L L) (F : IntermediateField K L)
    (hF : ∀ x : F, D (x : L) = 0) : Derivation F L L where
  toFun := D
  map_add' := D.map_add
  map_smul' x y := by
    change D ((x : L) * y) = (x : L) * D y
    rw [Derivation.leibniz, hF, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

/-- Changing the coefficient field does not change the underlying function. -/
@[simp] theorem overField_apply (D : Derivation K L L) (F : IntermediateField K L)
    (hF : ∀ x : F, D (x : L) = 0) (x : L) : overField D F hF x = D x := rfl

/-- A triangular Jacobian in every coordinate proves algebraic independence. -/
theorem algebraicIndependent_of_tri [CharZero L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ι → Derivation K L L) (g : ι → L) (l : List ι)
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) (ht : TriOK δ g l) :
    AlgebraicIndependent K g := by
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hne
  exact aeval_ne_zero_of_tri δ g l hnd ht hne
    (fun i _ ↦ List.mem_toFinset.mpr (hall i)) hp

/-- Triangularity survives the change to a field of constants. -/
theorem triOK_overField {ι : Type*} (δ : ι → Derivation K L L)
    (F : IntermediateField K L) (hF : ∀ i (x : F), δ i (x : L) = 0)
    (g : ι → L) (l : List ι) :
    TriOK (fun i ↦ overField (δ i) F (hF i)) g l ↔ TriOK δ g l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [triOK_cons, overField_apply, ih]

/-- The relative Jacobian criterion, with its constant-field hypothesis explicit. -/
theorem algebraicIndependent_overField_of_tri [CharZero L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ι → Derivation K L L) (F : IntermediateField K L)
    (hF : ∀ i (x : F), δ i (x : L) = 0)
    (g : ι → L) (l : List ι) (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) (ht : TriOK δ g l) :
    AlgebraicIndependent F g :=
  algebraicIndependent_of_tri (fun i ↦ overField (δ i) F (hF i)) g l hnd hall
    ((triOK_overField δ F hF g l).mpr ht)

/-- A practical relative criterion requiring only the specified generators
to be constants of all the Jacobian rows. -/
theorem algebraicIndependent_adjoin_of_tri [CharZero L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ι → Derivation K L L) (s : Set L)
    (hs : ∀ i x, x ∈ s → δ i x = 0)
    (g : ι → L) (l : List ι) (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) (ht : TriOK δ g l) :
    AlgebraicIndependent (IntermediateField.adjoin K s) g :=
  algebraicIndependent_overField_of_tri δ _
    (fun i x ↦ zero_on_adjoin (δ i) (hs i) x.property) g l hnd hall ht

end

end IntegrableSystems.CubeType.O2DirectPhase3.DerivationAdjoin
