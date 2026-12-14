/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagQuadraticSlice

/-!
# The quadratic diagonal restriction map

The restriction map has a two-dimensional image on the quadratic root space.
A trivial graph kernel therefore closes this case. The nontrivial-kernel case
is handled downstream in `DiagQuadraticKernel` and `DiagQuadraticTwo`, using a second
root surface. This module keeps the kernel hypothesis explicit.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticImage

open Polynomial DiagTwoSlices DiagQuadraticSlice

noncomputable section

variable {K : Type*} [Field K]

/-- Linear restriction of the actual sixteen squarefree coefficients. -/
def sliceMap (g : K × K × K × K) :
    MvPolynomial (Fin 8) K →ₗ[K] (Fin 4 → Polynomial K) where
  toFun Q := sliceCoefficients g (oddCoordinates Q)
  map_add' P Q := by
    funext j
    fin_cases j <;> simp [sliceCoefficients, clearedBlock, oddCoordinates,
      Multiaffine.recover] <;> ring
  map_smul' r Q := by
    funext j
    fin_cases j <;> simp [sliceCoefficients, clearedBlock, oddCoordinates,
      Multiaffine.recover, Polynomial.smul_eq_C_mul] <;> ring

/-- The two scalar multiples forced by a coprime quadratic root pair. -/
def rootPairMap (n d : Polynomial K) : K × K →ₗ[K] (Fin 4 → Polynomial K) where
  toFun z := ![-(n * C z.1), d * C z.1, -(n * C z.2), d * C z.2]
  map_add' z z' := by funext j; fin_cases j <;> simp <;> ring
  map_smul' r z := by
    funext j
    fin_cases j <;> simp [Polynomial.smul_eq_C_mul] <;> ring

/-- A zero restriction forces divisibility by the graph polynomial. -/
theorem graph_dvd_of_slice_zero [Infinite K] {g : K × K × K × K}
    (hg : gdet g ≠ 0) {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (hv : Q.vars ⊆ ParityPencil.oddSlots) (hz : sliceMap g Q = 0) :
    mobGraph g 1 2 ∣ Q := by
  apply DiagGraphKernel.dvd_of_weighted_vanish hg (by decide) (mobDen_ne_zero hg)
  intro x hx
  have he := cleared_evaluation g (oddCoordinates Q) (x 1) (x 2) (x 3) (x 7) hx
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  have h2 := congrFun hz 2
  have h3 := congrFun hz 3
  change sliceCoefficients g (oddCoordinates Q) 0 = 0 at h0
  change sliceCoefficients g (oddCoordinates Q) 1 = 0 at h1
  change sliceCoefficients g (oddCoordinates Q) 2 = 0 at h2
  change sliceCoefficients g (oddCoordinates Q) 3 = 0 at h3
  rw [h0, h1, h2, h3] at he
  simpa [mobDen, eval_eq_form hQ hv] using he

/-- On a quadratic root space the restriction map lands in a fixed
at-most-two-dimensional range. -/
theorem slice_mem_range [Infinite K] {g : K × K × K × K} (hg : gdet g ≠ 0)
    {n d : Polynomial K} (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hdeg : n.natDegree = 2 ∨ d.natDegree = 2)
    {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (hv : Q.vars ⊆ ParityPencil.oddSlots)
    (hr : VanishOnDiagRoot Q g 1 2 n d) : sliceMap g Q ∈ LinearMap.range (rootPairMap n d) := by
  obtain ⟨α, β, h0, h1, h2, h3⟩ := actual_two_parameters hQ hv hg hn hd hcop hdeg hr
  refine ⟨(α, β), ?_⟩
  funext j
  fin_cases j
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm

/-- A trivial graph kernel gives the desired dimension bound in the quadratic case. -/
theorem finrank_le_two_of_graph_kernel_zero [Infinite K]
    (U : Submodule K (MvPolynomial (Fin 8) K))
    {g : K × K × K × K} (hg : gdet g ≠ 0) {n d : Polynomial K}
    (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hdeg : n.natDegree = 2 ∨ d.natDegree = 2)
    (hMA : ∀ Q ∈ U, PolyMA Q) (hvars : ∀ Q ∈ U, Q.vars ⊆ ParityPencil.oddSlots)
    (hroot : ∀ Q ∈ U, VanishOnDiagRoot Q g 1 2 n d)
    (hker : ∀ Q ∈ U, mobGraph g 1 2 ∣ Q → Q = 0) : Module.finrank K U ≤ 2 := by
  let M := rootPairMap n d
  let F : U →ₗ[K] (Fin 4 → Polynomial K) := (sliceMap g).comp U.subtype
  have hmem (Q : U) : F Q ∈ LinearMap.range M :=
    slice_mem_range hg hn hd hcop hdeg (hMA Q.val Q.property)
      (hvars Q.val Q.property) (hroot Q.val Q.property)
  let f : U →ₗ[K] LinearMap.range M := F.codRestrict _ hmem
  have hf : Function.Injective f := by
    intro Q R hQR
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply hker (Q - R).val (Q - R).property
    apply graph_dvd_of_slice_zero hg (hMA _ (Q - R).property) (hvars _ (Q - R).property)
    have he : F Q = F R := congrArg Subtype.val hQR
    change F (Q - R) = 0
    rw [map_sub, he, sub_self]
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans
    ((LinearMap.finrank_range_le M).trans (by simp))

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticImage
