module

public import IntegrableSystems.Classification.CubeTypeO2ConjS2Defs

/-!
# `ConjS2` from the two S2 cases

Ticket O2F-36 of `docs/formalization/o2-conjS-tickets.md`: `conjS2_of` assembles `ConjS2` from
Case J (`S2CaseJ`) and Case Σ (`S2CaseSigma`), both named Props of `CubeTypeO2ConjS2Defs`.
By Theorem 13 (2) a rule of order two is `w2Poly F`; with `f := -F 0 0`, `S₁ := F 1 0 + F 0 0`,
`S₂ := F 1 1`, `S₃ := F 0 1 + F 0 0` one has `F = sigF f S₁ S₂ S₃`, and `S = 0` is Case J.

Not claimed: `S2CaseJ`, `S2CaseSigma` themselves.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2Thm5Statement IntegrableSystems.CubeType.O2SepIrr
open IntegrableSystems.CubeType.O2MainConditional IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjS

noncomputable section

variable {K : Type*} [Field K]

theorem MA4.neg {f : MvPolynomial (Fin 4) K} (h : MA4 f) : MA4 (-f) := by
  intro v; rw [degreeOf_neg]; exact h v

theorem MA4.add {f g : MvPolynomial (Fin 4) K} (hf : MA4 f) (hg : MA4 g) : MA4 (f + g) := fun v ↦
  (degreeOf_add_le v f g).trans (max_le (hf v) (hg v))

theorem conjS2_of (hJ : S2CaseJ (K := K)) (hSig : S2CaseSigma (K := K)) : ConjS2 (K := K) := by
  intro R hPM hIrr hvars hGA hW
  obtain ⟨F, hF, rfl⟩ := exists_w2Poly_of_mem hPM hW
  have hgood : GoodRule (w2Poly F) := ⟨hPM, hIrr, hvars, hGA⟩
  have h00 : MA4 (F 0 0) := hF 0 0
  have h01 : MA4 (F 0 1) := hF 0 1
  have h10 : MA4 (F 1 0) := hF 1 0
  have h11 : MA4 (F 1 1) := hF 1 1
  have hsig : F = sigF (-F 0 0) (F 1 0 + F 0 0) (F 1 1) (F 0 1 + F 0 0) := by
    funext a b
    fin_cases a <;> fin_cases b <;> simp [sigF]
  by_cases hS : F 1 0 + F 0 0 ≠ 0 ∨ F 1 1 ≠ 0 ∨ F 0 1 + F 0 0 ≠ 0
  · exfalso
    refine hSig (-F 0 0) _ _ _ h00.neg (h10.add h00) h11 (h01.add h00) hS ?_
    rw [← hsig]; exact hgood
  · push Not at hS
    obtain ⟨e1, e2, e3⟩ := hS
    have hjF : ∀ a b, F a b = C (jT a b) * F 0 1 := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [jT] <;>
        first | rfl | linear_combination e1 | linear_combination e2 | linear_combination e3 |
          linear_combination e1 - e3
    have hw : w2Poly F = w2Poly (jF (F 0 1)) := by
      congr 1; funext a b; exact hjF a b
    rw [hw]
    refine hJ (F 0 1) h01 ?_
    rw [← hw]; exact hgood

end

end IntegrableSystems.CubeType.O2ConjS2
