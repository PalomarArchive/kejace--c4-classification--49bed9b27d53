/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagRootAlgebra
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Linear reconstruction for diagonal-root coefficient spaces

The results here are standard linear algebra interfaces. A proof that the
actual diagonal-root space has the required injective coordinate map is a
separate obligation.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagRootLinear

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An injective pair of scalar coordinates reconstructs every vector from
one fixed pair of vectors, including when the image has dimension zero or one. -/
theorem exists_reconstruction_pair (f : V →ₗ[K] K × K) (hf : Function.Injective f) :
    ∃ v w : V, ∀ x : V, x = (f x).1 • v + (f x).2 • w := by
  refine ⟨f.leftInverse (1, 0), f.leftInverse (0, 1), ?_⟩
  intro x
  have hk : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hf
  calc
    x = f.leftInverse (f x) := (LinearMap.leftInverse_apply_of_inj hk x).symm
    _ = (f x).1 • f.leftInverse (1, 0) + (f x).2 • f.leftInverse (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp

/-- A vector space of dimension at most two admits two injective scalar coordinates. -/
theorem exists_injective_pair [FiniteDimensional K V] (h : Module.finrank K V ≤ 2) :
    ∃ f : V →ₗ[K] K × K, Function.Injective f := by
  apply finrank_le_iff_exists_linearMap.mp
  simpa using h

open MvPolynomial ParityPencil Finset

/-- Multi-affine polynomials supported on a fixed set of cube slots form a submodule. -/
def blockMA (S : Finset (Fin 8)) : Submodule K (MvPolynomial (Fin 8) K) where
  carrier := {P | PolyMA P ∧ P.vars ⊆ S}
  zero_mem' := by simp [PolyMA]
  add_mem' := by
    rintro P Q ⟨hP, hPv⟩ ⟨hQ, hQv⟩
    exact ⟨fun w ↦ (degreeOf_add_le w P Q).trans (max_le (hP w) (hQ w)),
      (vars_add_subset P Q).trans (union_subset hPv hQv)⟩
  smul_mem' := by
    rintro c P ⟨hP, hPv⟩
    rw [smul_eq_C_mul]
    exact ⟨fun w ↦ (degreeOf_C_mul_le P w c).trans (hP w),
      (vars_mul _ _).trans (by simpa using hPv)⟩

/-- Membership in a block records both multi-affinity and variable support. -/
@[simp] theorem mem_blockMA {S : Finset (Fin 8)} {P : MvPolynomial (Fin 8) K} :
    P ∈ blockMA S ↔ PolyMA P ∧ P.vars ⊆ S := Iff.rfl

/-- Squarefree coefficient coordinates on a multi-affine block. -/
def blockCoefficients (S : Finset (Fin 8)) :
    blockMA (K := K) S →ₗ[K] (Finset (Fin 8) → K) where
  toFun P := Multiaffine.recover (P : MvPolynomial (Fin 8) K)
  map_add' P Q := by ext U; simp [Multiaffine.recover]
  map_smul' c P := by ext U; simp [Multiaffine.recover]

/-- Multi-affine polynomials are determined by their squarefree coefficients. -/
theorem blockCoefficients_injective (S : Finset (Fin 8)) :
    Function.Injective (blockCoefficients (K := K) S) := by
  intro P Q h
  apply Subtype.ext
  calc
    (P : MvPolynomial (Fin 8) K) = Multiaffine.polynomial (Multiaffine.recover P.val) :=
      (Multiaffine.polynomial_recover P.val P.property.1).symm
    _ = Multiaffine.polynomial (Multiaffine.recover Q.val) := congrArg Multiaffine.polynomial h
    _ = Q := Multiaffine.polynomial_recover Q.val Q.property.1

/-- Every multi-affine block is finite dimensional. -/
instance finiteDimensional_blockMA (S : Finset (Fin 8)) :
    FiniteDimensional K (blockMA (K := K) S) :=
  FiniteDimensional.of_injective (blockCoefficients S) (blockCoefficients_injective S)

/-- A finite even/odd expansion has parity rank at most two whenever the odd
coefficient space admits two injective scalar coordinates. The coordinate map
is an explicit hypothesis, not a claim about the diagonal-root space. -/
theorem parityRankLE2_of_sum_injective_pair {ι : Type*} (s : Finset ι)
    (T : Submodule K (MvPolynomial (Fin 8) K)) (hT : T ≤ blockMA oddSlots)
    (E : ι → blockMA (K := K) evenSlots) (O : ι → T)
    (f : T →ₗ[K] K × K) (hf : Function.Injective f)
    {P : MvPolynomial (Fin 8) K} (hP : P = ∑ i ∈ s, (E i : MvPolynomial (Fin 8) K) * O i) :
    ParityRankLE2 P := by
  obtain ⟨v, w, hr⟩ := exists_reconstruction_pair f hf
  let A : MvPolynomial (Fin 8) K := ∑ i ∈ s, (f (O i)).1 • (E i : MvPolynomial (Fin 8) K)
  let B : MvPolynomial (Fin 8) K := ∑ i ∈ s, (f (O i)).2 • (E i : MvPolynomial (Fin 8) K)
  have hA : A ∈ blockMA evenSlots :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (E i).property
  have hB : B ∈ blockMA evenSlots :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (E i).property
  have hnB : -B ∈ blockMA evenSlots := Submodule.neg_mem _ hB
  have hv := hT v.property
  have hw := hT w.property
  refine ⟨A, -B, v, w, hA.1, hnB.1, hv.1, hw.1, hA.2, hnB.2, hv.2, hw.2, ?_⟩
  dsimp only [A, B]
  rw [hP, neg_mul, sub_neg_eq_add, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ho := congrArg (fun x : T ↦ (x : MvPolynomial (Fin 8) K)) (hr (O i))
  simp only [Submodule.coe_add, Submodule.coe_smul] at ho
  rw [ho]
  simp only [MvPolynomial.smul_eq_C_mul]
  ring

/-- The same finite-sum bridge, stated using a finite-dimensional bound. -/
theorem parityRankLE2_of_sum_finrank {ι : Type*} (s : Finset ι)
    (T : Submodule K (MvPolynomial (Fin 8) K)) [FiniteDimensional K T]
    (hT : T ≤ blockMA oddSlots) (hTdim : Module.finrank K T ≤ 2)
    (E : ι → blockMA (K := K) evenSlots) (O : ι → T)
    {P : MvPolynomial (Fin 8) K} (hP : P = ∑ i ∈ s, (E i : MvPolynomial (Fin 8) K) * O i) :
    ParityRankLE2 P := by
  obtain ⟨f, hf⟩ := exists_injective_pair hTdim
  exact parityRankLE2_of_sum_injective_pair s T hT E O f hf hP

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagRootLinear
