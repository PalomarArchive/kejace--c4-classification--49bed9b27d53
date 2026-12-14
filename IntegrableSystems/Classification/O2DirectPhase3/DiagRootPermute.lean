/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagRootNormalize
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotLowerPrivate

/-!
# Renaming and reversing diagonal-root surfaces

Permutations fixing the output coordinate preserve homogeneous root conditions.
An affine Möbius root can also be transported across the inverse graph by matrix
composition, with no division at a pole.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagRootPermute

open MvPolynomial Finset Function O2Direct

noncomputable section

variable {K : Type*} [Field K]

/-- Slot permutations preserve multi-affinity. -/
theorem polyMA_rename (e : Equiv.Perm (Fin 8)) {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) : PolyMA (rename e P) := by
  intro w
  have hdeg := degreeOf_rename_of_injective (p := P) e.injective (e.symm w)
  rw [Equiv.apply_symm_apply] at hdeg
  rw [hdeg]
  exact hP _

/-- Slot permutations preserve irreducibility. -/
theorem irreducible_rename (e : Equiv.Perm (Fin 8)) {P : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) : Irreducible (rename e P) :=
  (FaceLemmaAux.prime_rename_of_injective e.injective hP.prime).irreducible

/-- Slot permutations preserve full variable support. -/
theorem vars_full_rename (e : Equiv.Perm (Fin 8)) {P : MvPolynomial (Fin 8) K}
    (hv : P.vars = univ) : (rename e P).vars = univ := by
  apply Finset.eq_univ_of_forall
  intro w
  apply mem_vars_iff_degreeOf_ne_zero.mpr
  have hw := mem_vars_iff_degreeOf_ne_zero.mp (hv ▸ mem_univ (e.symm w))
  have hdeg := degreeOf_rename_of_injective (p := P) e.injective (e.symm w)
  rw [Equiv.apply_symm_apply] at hdeg
  rwa [hdeg]

/-- A permutation fixing slot 7 transports a homogeneous diagonal-root identity. -/
theorem vanish_rename {P : MvPolynomial (Fin 8) K} (e : Equiv.Perm (Fin 8))
    (h7 : e 7 = 7) {g : K × K × K × K} {u v : Fin 8} {n d : Polynomial K}
    (hr : VanishOnDiagRoot P g u v n d) :
    VanishOnDiagRoot (rename e P) g (e u) (e v) n d := by
  intro x a hu hg
  have hd : pderiv 7 (rename e P) = rename e (pderiv 7 P) := by
    simpa only [h7] using pderiv_rename e.injective 7 P
  have hb : evalVarZero 7 (rename e P) = rename e (evalVarZero 7 P) := by
    simpa only [h7] using OneSlotLowerPrivate.rename_zero e.injective P 7
  rw [hd, hb, eval_rename, eval_rename]
  exact hr (x ∘ e) a hu hg

/-- Reversing the graph composes an affine root with the adjugate matrix. -/
theorem vanish_reverse_mob {P : MvPolynomial (Fin 8) K}
    {g φ : K × K × K × K} {u v : Fin 8}
    (hr : VanishOnDiagRoot P g u v (mobNum φ) (mobDen φ)) :
    VanishOnDiagRoot P (gadj g) v u (mobNum (gmul φ (gadj g)))
      (mobDen (gmul φ (gadj g))) := by
  intro x a hv hgraph
  have hgraph' : (g.2.2.1 * x u + g.2.2.2) * x v = g.1 * x u + g.2.1 := by
    dsimp [gadj] at hgraph
    rw [hv]
    linear_combination -hgraph
  have hh := hr x (x u) rfl hgraph'
  simp only [mobNum, mobDen, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, gmul, gadj] at hh ⊢
  dsimp [gadj] at hgraph
  linear_combination (-g.2.2.1 * a + g.1) * hh -
    (MvPolynomial.eval x (pderiv 7 P) * φ.1 +
      MvPolynomial.eval x (evalVarZero 7 P) * φ.2.2.1) * hgraph

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagRootPermute
