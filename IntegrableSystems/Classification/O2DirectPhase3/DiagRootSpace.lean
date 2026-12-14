/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagRootSections

/-!
# The linear space of diagonal-root sections

Each fixed root-surface identity is linear in the cube polynomial. Intersecting
three such submodules with the odd multi-affine block makes the remaining
dimension question precise. The rank bound itself is an explicit hypothesis;
this file does not prove diagonal-root closure.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagRootLinear

open Function Finset MvPolynomial ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- The polynomials satisfying a fixed diagonal-root identity form a submodule. -/
def rootSpace (g : K × K × K × K) (u v : Fin 8) (n d : Polynomial K) :
    Submodule K (MvPolynomial (Fin 8) K) where
  carrier := {P | VanishOnDiagRoot P g u v n d}
  zero_mem' := by intro x a _ _; simp [O2Direct.evalVarZero]
  add_mem' := by
    intro P Q hP hQ x a hu hg
    have hp := hP x a hu hg
    have hq := hQ x a hu hg
    simp only [O2Direct.evalVarZero, map_add] at hp hq ⊢
    linear_combination hp + hq
  smul_mem' := by
    intro c P hP x a hu hg
    have hp := hP x a hu hg
    simp only [O2Direct.evalVarZero, map_smul, Derivation.map_smul, smul_eval] at hp ⊢
    linear_combination c * hp

/-- Membership is precisely the original homogeneous root-surface predicate. -/
@[simp] theorem mem_rootSpace {g : K × K × K × K} {u v : Fin 8} {n d : Polynomial K}
    {P : MvPolynomial (Fin 8) K} :
    P ∈ rootSpace g u v n d ↔ VanishOnDiagRoot P g u v n d := Iff.rfl

/-- The odd multi-affine space satisfying three prescribed root identities.
Independent diagonal maps are allowed; the O2 interface uses the same map three times. -/
def tripleRootSpace (g12 g13 g23 : K × K × K × K)
    (n4 d4 n5 d5 n6 d6 : Polynomial K) : Submodule K (MvPolynomial (Fin 8) K) :=
  blockMA oddSlots ⊓ rootSpace g12 1 2 n4 d4 ⊓ rootSpace g13 1 3 n5 d5 ⊓
    rootSpace g23 2 3 n6 d6

/-- The root space is a subspace of the odd multi-affine block. -/
theorem tripleRootSpace_le_block (g12 g13 g23 : K × K × K × K)
    (n4 d4 n5 d5 n6 d6 : Polynomial K) :
    tripleRootSpace g12 g13 g23 n4 d4 n5 d5 n6 d6 ≤ blockMA oddSlots := by
  intro P hP
  exact hP.1.1.1

/-- The constrained odd space is finite dimensional, independently of any rank bound. -/
instance finiteDimensional_tripleRootSpace (g12 g13 g23 : K × K × K × K)
    (n4 d4 n5 d5 n6 d6 : Polynomial K) :
    FiniteDimensional K (tripleRootSpace g12 g13 g23 n4 d4 n5 d5 n6 d6) := by
  unfold tripleRootSpace
  infer_instance

/-- Every even-variable section of a rule with the three roots belongs to their
constrained odd space. No irreducibility or agreement assumption is needed. -/
theorem freezePoly_mem_tripleRootSpace [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {g12 g13 g23 : K × K × K × K} {n4 d4 n5 d5 n6 d6 : Polynomial K}
    (h12 : VanishOnDiagRoot P g12 1 2 n4 d4)
    (h13 : VanishOnDiagRoot P g13 1 3 n5 d5)
    (h23 : VanishOnDiagRoot P g23 2 3 n6 d6) (z : Fin 8 → K) :
    freezePoly evenSlots z P ∈ tripleRootSpace g12 g13 g23 n4 d4 n5 d5 n6 d6 := by
  have hv : (freezePoly evenSlots z P).vars ⊆ oddSlots := by
    intro j hj
    have hnot := (Finset.mem_sdiff.mp (vars_freezePoly_subset evenSlots z P hj)).2
    exact (show evenSlotsᶜ = oddSlots by decide) ▸ Finset.mem_compl.mpr hnot
  exact ⟨⟨⟨⟨polyMA_freezePoly hP evenSlots z, hv⟩,
      vanishOnDiagRoot_freezePoly h12 (by decide) (by decide) (by decide) z⟩,
    vanishOnDiagRoot_freezePoly h13 (by decide) (by decide) (by decide) z⟩,
    vanishOnDiagRoot_freezePoly h23 (by decide) (by decide) (by decide) z⟩

/-- An injective pair of coordinates on the constrained odd space suffices for
the parity-rank conclusion. Constructing that pair remains a separate obligation. -/
theorem parityRankLE2_of_rootSpace_injective [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {g12 g13 g23 : K × K × K × K} {n4 d4 n5 d5 n6 d6 : Polynomial K}
    (h12 : VanishOnDiagRoot P g12 1 2 n4 d4)
    (h13 : VanishOnDiagRoot P g13 1 3 n5 d5)
    (h23 : VanishOnDiagRoot P g23 2 3 n6 d6)
    (f : tripleRootSpace g12 g13 g23 n4 d4 n5 d5 n6 d6 →ₗ[K] K × K)
    (hf : Function.Injective f) : ParityRankLE2 P := by
  exact parityRankLE2_of_sections_injective_pair hP _
    (tripleRootSpace_le_block _ _ _ _ _ _ _ _ _)
    (fun S ↦ freezePoly_mem_tripleRootSpace hP h12 h13 h23 (boolVec S)) f hf

/-- Dimension at most two of the constrained odd space implies parity rank at
most two of the original rule. The dimension bound is retained explicitly. -/
theorem parityRankLE2_of_rootSpace_finrank [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {g12 g13 g23 : K × K × K × K} {n4 d4 n5 d5 n6 d6 : Polynomial K}
    (h12 : VanishOnDiagRoot P g12 1 2 n4 d4)
    (h13 : VanishOnDiagRoot P g13 1 3 n5 d5)
    (h23 : VanishOnDiagRoot P g23 2 3 n6 d6)
    (hdim : Module.finrank K (tripleRootSpace g12 g13 g23 n4 d4 n5 d5 n6 d6) ≤ 2) :
    ParityRankLE2 P := by
  obtain ⟨f, hf⟩ := exists_injective_pair hdim
  exact parityRankLE2_of_rootSpace_injective hP h12 h13 h23 f hf

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagRootLinear
