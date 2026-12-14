/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaNV

/-!
# O2 Direct-Proof Phase 3 — `FaceLemmaSubst`: partial substitution of constant slots

For derivations `δ` of a field `L`, a point `g` whose entries outside the slots `S` are constants,
`constSubst g S` substitutes those constant entries into a polynomial with constant coefficients.

* `eval₂_constSubst`: evaluation is unchanged;
* `vars_constSubst`: the result only involves the slots `S`;
* `pderiv_constSubst`: substitution commutes with `∂_s` for `s ∈ S`;
* `constSubst_eq_zero_of_eval`: with a nondegenerate Jacobian on `S`, vanishing at `g` forces the
  substituted polynomial to vanish (the Jacobian criterion with parameters);
* `constSubst_wronskian_eq_zero`: if `α F₀ = β F₁` after substitution with `(α, β) ≠ 0`, the
  substituted Wronskian `F₀ ∂_s F₁ − F₁ ∂_s F₀` vanishes.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux

open Function Finset MvPolynomial

noncomputable section

variable {K L : Type*} [CommRing K] [Field L] [Algebra K L] {ι : Type*}
variable {σ : Type*} [DecidableEq σ]
variable (δ : ι → Derivation K L L) (g : σ → L) (S : Finset σ)
  (hg : ∀ s ∉ S, ∀ i, δ i (g s) = 0)

/-- Substitution of the constant entries of `g` outside `S`. -/
def constSubst : MvPolynomial σ (constSubring δ) →ₐ[constSubring δ] MvPolynomial σ (constSubring δ) :=
  bind₁ fun s ↦ if hs : s ∈ S then X s else C ⟨g s, hg s hs⟩

private theorem constSubst_C (a : constSubring δ) :
    constSubst δ g S hg (C a) = C a := by
  rw [constSubst, bind₁_C_right]

private theorem constSubst_X (s : σ) :
    constSubst δ g S hg (X s) = if hs : s ∈ S then X s else C ⟨g s, hg s hs⟩ := by
  classical
  rw [constSubst, bind₁_X_right]

theorem eval₂_constSubst (z : σ → L) (Ψ : MvPolynomial σ (constSubring δ)) :
    eval₂ (constSubring δ).subtype z (constSubst δ g S hg Ψ) =
      eval₂ (constSubring δ).subtype (fun s ↦ if s ∈ S then z s else g s) Ψ := by
  rw [← coe_eval₂Hom, constSubst, eval₂Hom_bind₁, coe_eval₂Hom]
  congr 1
  funext s
  by_cases hs : s ∈ S
  · simp [hs]
  · simp [hs]

theorem vars_constSubst (Ψ : MvPolynomial σ (constSubring δ)) :
    (constSubst δ g S hg Ψ).vars ⊆ S := by
  rw [constSubst]
  refine (vars_bind₁ _ _).trans fun u hu ↦ ?_
  simp only [Finset.mem_biUnion] at hu
  obtain ⟨t, -, hu⟩ := hu
  split_ifs at hu with h
  · rw [vars_X, Finset.mem_singleton] at hu; exact hu ▸ h
  · simp at hu

theorem pderiv_constSubst {s : σ} (hs : s ∈ S) (Ψ : MvPolynomial σ (constSubring δ)) :
    pderiv s (constSubst δ g S hg Ψ) = constSubst δ g S hg (pderiv s Ψ) := by
  induction Ψ using MvPolynomial.induction_on with
  | C a => simp [constSubst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih =>
    rw [map_mul, Derivation.leibniz, ih, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, constSubst_X, pderiv_X, Pi.single_apply]
    by_cases hn : n ∈ S
    · by_cases hns : n = s
      · subst hns; simp [hn]
      · simp [hn, Ne.symm hns, hns]
    · have hns : n ≠ s := fun h ↦ hn (h ▸ hs)
      simp [hn, Ne.symm hns, hns]

/-- **Jacobian criterion with parameters.** -/
theorem constSubst_eq_zero_of_eval [CharZero L] [Fintype σ]
    (hnd : ∀ v : σ → L, (∀ i, ∑ k ∈ S, v k * δ i (g k) = 0) → ∀ k ∈ S, v k = 0)
    (Ψ : MvPolynomial σ (constSubring δ))
    (h0 : eval₂ (constSubring δ).subtype g Ψ = 0) : constSubst δ g S hg Ψ = 0 := by
  refine jacobian_criterion δ g S hnd _ (vars_constSubst δ g S hg Ψ) ?_
  rw [eval₂_constSubst]
  convert h0 using 2
  funext s
  split_ifs <;> rfl

/-- **Proportional pairs have vanishing Wronskian.** -/
theorem constSubst_wronskian_eq_zero {s : σ} (hs : s ∈ S) (α β : constSubring δ)
    (hαβ : α ≠ 0 ∨ β ≠ 0) (Ψ₀ Ψ₁ : MvPolynomial σ (constSubring δ))
    (h : constSubst δ g S hg (C α * Ψ₀ - C β * Ψ₁) = 0) :
    constSubst δ g S hg (Ψ₀ * pderiv s Ψ₁ - Ψ₁ * pderiv s Ψ₀) = 0 := by
  set F₀ := constSubst δ g S hg Ψ₀
  set F₁ := constSubst δ g S hg Ψ₁
  have hrel : C α * F₀ = C β * F₁ := by
    rw [map_sub, map_mul, map_mul, constSubst_C, constSubst_C] at h
    exact sub_eq_zero.mp h
  have hW : constSubst δ g S hg (Ψ₀ * pderiv s Ψ₁ - Ψ₁ * pderiv s Ψ₀) =
      F₀ * pderiv s F₁ - F₁ * pderiv s F₀ := by
    rw [map_sub, map_mul, map_mul, ← pderiv_constSubst δ g S hg hs,
      ← pderiv_constSubst δ g S hg hs]
  rw [hW]
  have hd : C α * pderiv s F₀ = C β * pderiv s F₁ := by
    have := congrArg (pderiv s) hrel
    rwa [pderiv_C_mul, pderiv_C_mul] at this
  rcases hαβ with hα | hβ
  · have hCα : (C α : MvPolynomial σ (constSubring δ)) ≠ 0 := by
      rwa [Ne, C_eq_zero]
    refine (mul_eq_zero.mp ?_).resolve_left hCα
    linear_combination pderiv s F₁ * hrel - F₁ * hd
  · have hCβ : (C β : MvPolynomial σ (constSubring δ)) ≠ 0 := by
      rwa [Ne, C_eq_zero]
    refine (mul_eq_zero.mp ?_).resolve_left hCβ
    linear_combination pderiv s F₀ * hrel - F₀ * hd

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
