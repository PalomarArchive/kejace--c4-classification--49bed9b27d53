/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagRootAlgebra

/-!
# Coprime polynomial pairs with a saturated degree bound

The homogeneous relation `n*A + d*B = 0` for a coprime pair `(n,d)` forces
`(A,B) = L*(d,-n)`. When the allowed degrees are already used by `n` or `d`,
the multiplier is a scalar. This is the polynomial-division part of the
diagonal-root restriction calculation, with no cube-consistency assumption.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagCoprimeRestriction

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- A homogeneous relation between a coprime pair has a single polynomial multiplier. -/
theorem pair_factor {n d A B : Polynomial K} (hd : d ≠ 0)
    (hcop : IsCoprime n d) (h : n * A + d * B = 0) :
    ∃ L : Polynomial K, A = d * L ∧ B = -(n * L) := by
  have hdA : d ∣ A := hcop.symm.dvd_of_dvd_mul_left (by
    refine ⟨-B, ?_⟩
    linear_combination h)
  obtain ⟨L, hA⟩ := hdA
  have hz : d * (B + n * L) = 0 := by
    rw [hA] at h
    linear_combination h
  exact ⟨L, hA, eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left hd)⟩

/-- If one member uses the entire allowed degree, the multiplier is a scalar. -/
theorem scalar_of_degree_bound {n d A B : Polynomial K} {N : ℕ}
    (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hA : A.natDegree ≤ N) (hB : B.natDegree ≤ N)
    (hdeg : n.natDegree = N ∨ d.natDegree = N) (h : n * A + d * B = 0) :
    ∃ l : K, A = d * C l ∧ B = -(n * C l) := by
  obtain ⟨L, heA, heB⟩ := pair_factor hd hcop h
  by_cases hL : L = 0
  · exact ⟨0, by simpa [hL] using heA, by simpa [hL] using heB⟩
  have hLdeg : L.natDegree = 0 := by
    rcases hdeg with hnN | hdN
    · rw [heB, natDegree_neg, natDegree_mul hn hL, hnN] at hB
      omega
    · rw [heA, natDegree_mul hd hL, hdN] at hA
      omega
  have heL : L = C (L.coeff 0) := eq_C_of_natDegree_eq_zero hLdeg
  exact ⟨L.coeff 0, heA.trans (congrArg (fun q ↦ d * q) heL),
    heB.trans (congrArg (fun q ↦ -(n * q)) heL)⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagCoprimeRestriction
