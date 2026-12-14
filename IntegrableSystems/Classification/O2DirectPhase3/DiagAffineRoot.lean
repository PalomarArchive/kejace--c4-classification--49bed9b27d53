/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagRootNormalize
public import IntegrableSystems.Classification.O2DirectPhase3.DiagConstantRoot

/-!
# Diagonal root pairs of degree at most one

Affine polynomial pairs include both constant projective roots and invertible
Möbius roots. The two checked cases give closure without a genericity condition
on the pair coefficients. The full degree-two problem remains separate.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagAffineRoot

open Finset MvPolynomial O2Direct ParityPencil
open DiagRootNormalize DiagConstantRoot

noncomputable section

variable {K : Type*} [Field K]

/-- Three independent diagonal surfaces with affine homogeneous root pairs
force parity rank at most two, allowing all constant and infinite roots. -/
theorem parityRankLE2_of_affine_roots [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hP : PolyMA P)
    (hvars : P.vars = univ) {g12 g13 g23 : K × K × K × K}
    (h12 : gdet g12 ≠ 0) (h13 : gdet g13 ≠ 0) (h23 : gdet g23 ≠ 0)
    {n₄ d₄ n₅ d₅ n₆ d₆ : Polynomial K}
    (hn4 : ¬(n₄ = 0 ∧ d₄ = 0)) (hn5 : ¬(n₅ = 0 ∧ d₅ = 0))
    (hn6 : ¬(n₆ = 0 ∧ d₆ = 0))
    (h4n : n₄.natDegree ≤ 1) (h4d : d₄.natDegree ≤ 1)
    (h5n : n₅.natDegree ≤ 1) (h5d : d₅.natDegree ≤ 1)
    (h6n : n₆.natDegree ≤ 1) (h6d : d₆.natDegree ≤ 1)
    (hr4 : VanishOnDiagRoot P g12 1 2 n₄ d₄)
    (hr5 : VanishOnDiagRoot P g13 1 3 n₅ d₅)
    (hr6 : VanishOnDiagRoot P g23 2 3 n₆ d₆) : ParityRankLE2 P := by
  rcases affine_pair_dichotomy hn4 h4n h4d with ⟨n₀, d₀, hnd, hc⟩ | ⟨ψ, hψ, hnψ, hdψ⟩
  · exact parityRankLE2_of_constant_first hirr hP hvars h12 h13 h23 hn4 hn5 hn6 hnd hc hr4 hr5 hr6
  rcases affine_pair_dichotomy hn5 h5n h5d with ⟨n₀, d₀, hnd, hc⟩ | ⟨χ, hχ, hnχ, hdχ⟩
  · exact parityRankLE2_of_constant_second hirr hP hvars h12 h13 h23 hn4 hn5 hn6 hnd hc hr4 hr5 hr6
  rcases affine_pair_dichotomy hn6 h6n h6d with ⟨n₀, d₀, hnd, hc⟩ | ⟨φ, hφ, hnφ, hdφ⟩
  · exact parityRankLE2_of_constant_third hirr hP hvars h12 h13 h23 hn4 hn5 hn6 hnd hc hr4 hr5 hr6
  rw [hnψ, hdψ] at hr4
  rw [hnχ, hdχ] at hr5
  rw [hnφ, hdφ] at hr6
  exact parityRankLE2_of_three_mob_vanish hP g23 φ g13 χ g12 ψ h23 hφ h13 hχ h12 hψ
    (fun x a h1 h2 hu hv h7 ↦ vanish_of_vanishOnDiagRoot_mob hP hr6 x a h1 h2 hu hv h7)
    (fun x a h1 h2 hu hv h7 ↦ vanish_of_vanishOnDiagRoot_mob hP hr5 x a h1 h2 hu hv h7)
    (fun x a h1 h2 hu hv h7 ↦ vanish_of_vanishOnDiagRoot_mob hP hr4 x a h1 h2 hu hv h7)

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagAffineRoot
