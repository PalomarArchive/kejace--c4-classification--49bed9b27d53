/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotAdditiveConflict
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPairTypes

/-!
# The all-additive one-slot factors share one double root

This closes reviewed §10.5(b). Actual Y identities first reduce the high
factors to two root classes. If distinct, a common frame gives a forbidden
Frobenius pattern. Consequently the common additive endgame applies.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditiveAlignment

open Function Finset MvPolynomial O2Direct OneSlotQuadratics OneSlotPairDiscriminants
open OneSlotQuadraticFrames OneSlotQuadraticProportional OneSlotCommonFrame OneSlotClearedPaths
open OneSlotPairTypes OneSlotAdditiveConflict OneSlotDoubleFrames

noncomputable section

variable {K : Type*} [Field K] [Infinite K] [CharZero K] [IsAlgClosed K]

/-- The two possible double-root classes coincide. -/
theorem additive_roots_aligned {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) (hA : ∀ j k : Fin 3, j ≠ k → discr (q j (high k)) = 0) :
    Proportional (q 0 5) (q 0 6) := by
  by_contra hnp
  obtain ⟨g, a, b, hg, _, _, ha, hb⟩ := two_double_frames (hF.2.1 0 5) (hF.2.1 0 6)
    (hA 0 1 (by decide)) (hA 0 2 (by decide)) hnp
  have hY := additive_Y_proportional hirr hMA hvars hGA hF hA
  have h14 : Proportional (q 1 4) (q 0 5) := proportional_symm (hY 2 0)
  have h24 : Proportional (q 2 4) (q 0 5) := proportional_symm (hY 0 0)
  have h16 : Proportional (q 1 6) (q 0 6) := proportional_symm (hY 2 1)
  have h25 : Proportional (q 2 5) (q 0 6) := proportional_symm (hY 0 1)
  obtain ⟨a14, _, h14⟩ := h14
  obtain ⟨a24, _, h24⟩ := h24
  obtain ⟨a16, _, h16⟩ := h16
  obtain ⟨a25, _, h25⟩ := h25
  apply normalized_conflict hirr hMA hvars hF hg ha hb
    (a14 := a14 * a) (a16 := a16 * b) (a24 := a24 * a) (a25 := a25 * b)
  · rw [h14, pull_smul, ha]
    funext i
    fin_cases i <;> simp
  · rw [h16, pull_smul, hb]
    funext i
    fin_cases i <;> simp
  · rw [h24, pull_smul, ha]
    funext i
    fin_cases i <;> simp
  · rw [h25, pull_smul, hb]
    funext i
    fin_cases i <;> simp

/-- All six high-coordinate factors are proportional to the same double-root quadratic. -/
theorem additive_high_proportional {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) (hA : ∀ j k : Fin 3, j ≠ k → discr (q j (high k)) = 0) :
    ∀ j k, high k ∈ active (high j) → Proportional (q j (high k)) (q 0 5) := by
  have h05 := proportional_refl (q 0 5)
  have h06 := proportional_symm (additive_roots_aligned hirr hMA hvars hGA hF hA)
  have hY := additive_Y_proportional hirr hMA hvars hGA hF hA
  have h14 : Proportional (q 1 4) (q 0 5) := proportional_symm (hY 2 0)
  have h24 : Proportional (q 2 4) (q 0 5) := proportional_symm (hY 0 0)
  have h16 : Proportional (q 1 6) (q 0 5) := proportional_trans (proportional_symm (hY 2 1)) h06
  have h25 : Proportional (q 2 5) (q 0 5) := proportional_trans (proportional_symm (hY 0 1)) h06
  intro j k hk
  fin_cases j <;> fin_cases k
  all_goals first
    | exact h05 | exact h06 | exact h14 | exact h16 | exact h24 | exact h25
    | simp [high, active] at hk

/-- The actual all-additive branch has a common additive frame, constructed from its factor data. -/
theorem exists_additive_common_frame {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) (hA : ∀ j k : Fin 3, j ≠ k → discr (q j (high k)) = 0) :
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧ ∀ j k : Fin 3,
      (splitDet (cubePull P (fun _ ↦ g)) (high j)).degreeOf (high k) = 0 := by
  apply additive_of_proportional hMA hF (hF.2.1 0 5) (hA 0 1 (by decide))
  intro j k hk
  obtain ⟨a, _, ha⟩ := additive_high_proportional hirr hMA hvars hGA hF hA j k hk
  exact ⟨a, ha⟩

/-- The all-additive branch closes with the independent classification conclusion. -/
theorem irrClass_of_all_additive {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hNE2 : ¬ EscapeE2 P)
    {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q)
    (hA : ∀ j k : Fin 3, j ≠ k → discr (q j (high k)) = 0) : O2Thm5Statement.IrrClass P := by
  apply irrClass_of_proportional hirr hMA hvars hGA hNE2 hF (hF.2.1 0 5) (hA 0 1 (by decide))
  intro j k hk
  obtain ⟨a, _, ha⟩ := additive_high_proportional hirr hMA hvars hGA hF hA j k hk
  exact ⟨a, ha⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditiveAlignment
