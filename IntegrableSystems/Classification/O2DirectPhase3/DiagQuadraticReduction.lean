/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagAffineRoot

/-!
# Reduction to the quadratic diagonal-root case

After cancelling common factors, constant roots and affine pairs are closed.
Thus full diagonal-root closure is equivalent to the case of three nonconstant
coprime pairs with at least one quadratic member. This file states that last
case as an explicit hypothesis. The downstream theorem `DiagRootClosure.nonconstantQuadratic`
now discharges it; this reduction file retains its independent interface.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticReduction

open Finset MvPolynomial O2Direct ParityPencil
open DiagRootNormalize DiagConstantRoot DiagAffineRoot

noncomputable section

variable {K : Type*} [Field K]

/-- The genuinely quadratic, nonconstant, coprime case of the diagonal-root problem.
Proved downstream by `DiagRootClosure.nonconstantQuadratic` over every infinite field. -/
def NonconstantQuadraticProp (K : Type*) [Field K] : Prop :=
  ∀ (P : MvPolynomial (Fin 8) K), Irreducible P → PolyMA P → P.vars = univ →
    ∀ (g : K × K × K × K) (n₄ d₄ n₅ d₅ n₆ d₆ : Polynomial K), gdet g ≠ 0 →
      IsCoprime n₄ d₄ → IsCoprime n₅ d₅ → IsCoprime n₆ d₆ →
      ¬ IsConstantPair n₄ d₄ → ¬ IsConstantPair n₅ d₅ → ¬ IsConstantPair n₆ d₆ →
      n₄.natDegree ≤ 2 → d₄.natDegree ≤ 2 → n₅.natDegree ≤ 2 → d₅.natDegree ≤ 2 →
      n₆.natDegree ≤ 2 → d₆.natDegree ≤ 2 →
      (n₄.natDegree = 2 ∨ d₄.natDegree = 2 ∨ n₅.natDegree = 2 ∨ d₅.natDegree = 2 ∨
        n₆.natDegree = 2 ∨ d₆.natDegree = 2) →
      VanishOnDiagRoot P g 1 2 n₄ d₄ → VanishOnDiagRoot P g 1 3 n₅ d₅ →
      VanishOnDiagRoot P g 2 3 n₆ d₆ → ParityRankLE2 P

/-- Constant roots and degree-one pairs leave only the stated quadratic obligation. -/
theorem diagRootsClosed_of_nonconstant_quadratic [Infinite K]
    (hquad : NonconstantQuadraticProp K) : DiagRootsClosedProp K := by
  intro P hirr hP hvars hs
  obtain ⟨g, n₄, d₄, n₅, d₅, n₆, d₆, hg, hp4, hp5, hp6,
    h4n, h4d, h5n, h5d, h6n, h6d, hr4, hr5, hr6⟩ := hs
  obtain ⟨n4, d4, hc4, hp4', h4n', h4d', hr4'⟩ := exists_coprime_root hg (by decide) hp4 hr4
  obtain ⟨n5, d5, hc5, hp5', h5n', h5d', hr5'⟩ := exists_coprime_root hg (by decide) hp5 hr5
  obtain ⟨n6, d6, hc6, hp6', h6n', h6d', hr6'⟩ := exists_coprime_root hg (by decide) hp6 hr6
  have hn4 := h4n'.trans h4n
  have hd4 := h4d'.trans h4d
  have hn5 := h5n'.trans h5n
  have hd5 := h5d'.trans h5d
  have hn6 := h6n'.trans h6n
  have hd6 := h6d'.trans h6d
  by_cases hconst4 : IsConstantPair n4 d4
  · obtain ⟨n, d, hnd, hc⟩ := hconst4
    exact parityRankLE2_of_constant_first hirr hP hvars hg hg hg hp4' hp5' hp6'
      hnd hc hr4' hr5' hr6'
  by_cases hconst5 : IsConstantPair n5 d5
  · obtain ⟨n, d, hnd, hc⟩ := hconst5
    exact parityRankLE2_of_constant_second hirr hP hvars hg hg hg hp4' hp5' hp6'
      hnd hc hr4' hr5' hr6'
  by_cases hconst6 : IsConstantPair n6 d6
  · obtain ⟨n, d, hnd, hc⟩ := hconst6
    exact parityRankLE2_of_constant_third hirr hP hvars hg hg hg hp4' hp5' hp6'
      hnd hc hr4' hr5' hr6'
  by_cases hlin : n4.natDegree ≤ 1 ∧ d4.natDegree ≤ 1 ∧ n5.natDegree ≤ 1 ∧
      d5.natDegree ≤ 1 ∧ n6.natDegree ≤ 1 ∧ d6.natDegree ≤ 1
  · obtain ⟨h4n, h4d, h5n, h5d, h6n, h6d⟩ := hlin
    exact parityRankLE2_of_affine_roots hirr hP hvars hg hg hg hp4' hp5' hp6'
      h4n h4d h5n h5d h6n h6d hr4' hr5' hr6'
  · apply hquad P hirr hP hvars g n4 d4 n5 d5 n6 d6 hg hc4 hc5 hc6
      hconst4 hconst5 hconst6 hn4 hd4 hn5 hd5 hn6 hd6 ?_ hr4' hr5' hr6'
    omega

/-- The reduction is exact: the remaining quadratic case is equivalent to full
diagonal-root closure. This equivalence does not assert either proposition. -/
theorem diagRootsClosed_iff_nonconstant_quadratic [Infinite K] :
    DiagRootsClosedProp K ↔ NonconstantQuadraticProp K := by
  constructor
  · intro h P hirr hP hvars g n₄ d₄ n₅ d₅ n₆ d₆ hg _ _ _
      hn4 hn5 hn6 h4n h4d h5n h5d h6n h6d _ hr4 hr5 hr6
    apply h P hirr hP hvars
    exact ⟨g, n₄, d₄, n₅, d₅, n₆, d₆, hg,
      (fun hz ↦ (nonconstant_ne_zero hn4).1 hz.1),
      (fun hz ↦ (nonconstant_ne_zero hn5).1 hz.1),
      (fun hz ↦ (nonconstant_ne_zero hn6).1 hz.1),
      h4n, h4d, h5n, h5d, h6n, h6d, hr4, hr5, hr6⟩
  · exact diagRootsClosed_of_nonconstant_quadratic

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticReduction
