/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.MiddleTwoTermSeparation
public import IntegrableSystems.Classification.O2DirectPhase3.MiddleTwoTermDeterminants
public import IntegrableSystems.Classification.O2DirectPhase3.TwoTermEscape

/-!
# The literal C two-cycle forces E2

Original generic agreement, the literal four-path identity, pair separation,
and direct D1/D5 differentiation give E2_23_26 or E2_13_15.
The normal form remains an explicit input for the actual face attachment.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.MiddleTwoTermEscape

open Function Finset MvPolynomial O2Direct O2DirectPhase2
open MobiusGraphFactor MiddleTwoTermSeparation MiddleTwoTermDeterminants
open TwoTermEscape TwoTermDeterminants
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

private def compress13 : Fin 8 → Fin 4 := ![0,1,0,2,0,3,0,0]

private theorem rename_compress13 (Q : MvPolynomial (Fin 8) K)
    (hs : Q.vars ⊆ {0,1,3,5}) :
    rename face13LoMap (rename compress13 Q) = Q := by
  rw [rename_rename, rename_eq_aeval]
  conv_rhs => rw [← aeval_X_left_apply Q]
  apply aeval_congr_vars
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5 by simpa using hs hi) with
    rfl | rfl | rfl | rfl <;> rfl

theorem escapeE2_of_supported_cross {P n d : MvPolynomial (Fin 8) K}
    (hd : d ≠ 0) (hns : n.vars ⊆ {0,1,3,5}) (hds : d.vars ⊆ {0,1,3,5})
    (he : splitDet P 1 * d = splitDet P 5 * n) : EscapeE2_13_15 P := by
  refine ⟨rename compress13 n, rename compress13 d,
    fun hz ↦ hd (by rw [← rename_compress13 d hds, hz, map_zero]), ?_⟩
  simpa only [rename_compress13 d hds, rename_compress13 n hns] using he

theorem escapeE2_of_separated {P q r a b c d : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hD5 : splitDet P 5 ≠ 0)
    (hqs : q.vars ⊆ {1,3,4,6}) (hrs : r.vars ⊆ {1,3,4,6})
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (has : a.vars ⊆ {1,3}) (hbs : b.vars ⊆ {1,3})
    (hcs : c.vars ⊆ {4,6}) (hds : d.vars ⊆ {4,6})
    {φ ψ : K × K × K × K}
    (he : P = mobGraph φ 0 5 * q * mobGraph φ 2 7 +
      mobGraph ψ 0 5 * r * mobGraph ψ 2 7)
    (hsep : r * b * d = q * a * c) : EscapeE2_13_15 P := by
  have hW : graphCross φ ψ 0 ≠ 0 := by
    intro hz
    apply hD5
    rw [splitDet_five hMA hqs hrs he, hz]
    ring
  have hlog := logarithmic_cross 1 hd
    (pderiv_eq_zero_of_notMem_vars (fun hm ↦
      (by decide : (1 : Fin 8) ∉ ({4,6} : Finset (Fin 8))) (hcs hm)))
    (pderiv_eq_zero_of_notMem_vars (fun hm ↦
      (by decide : (1 : Fin 8) ∉ ({4,6} : Finset (Fin 8))) (hds hm))) hsep
  have hcross : splitDet P 1 * (graphCross φ ψ 0 * a * b) =
      splitDet P 5 * (-(mobGraph φ 0 5 * mobGraph ψ 0 5) *
        (b * pderiv 1 a - a * pderiv 1 b)) := by
    rw [splitDet_one hMA hqs hrs he, splitDet_five hMA hqs hrs he]
    linear_combination -graphCross φ ψ 2 * mobGraph φ 0 5 *
      mobGraph ψ 0 5 * graphCross φ ψ 0 * hlog
  have hab : a.vars ⊆ ({0,1,3,5} : Finset (Fin 8)) ∧
      b.vars ⊆ ({0,1,3,5} : Finset (Fin 8)) :=
    ⟨has.trans (by decide), hbs.trans (by decide)⟩
  have hg (g : K × K × K × K) :
      (mobGraph g 0 5).vars ⊆ ({0,1,3,5} : Finset (Fin 8)) :=
    (vars_mobGraphGen_subset g 0 5).trans (by decide)
  have hl : (b * pderiv 1 a - a * pderiv 1 b).vars ⊆
      ({0,1,3,5} : Finset (Fin 8)) :=
    (vars_sub_subset _).trans (union_subset
      ((vars_mul _ _).trans (union_subset hab.2 ((vars_pderiv_subset 1 a).trans hab.1)))
      ((vars_mul _ _).trans (union_subset hab.1 ((vars_pderiv_subset 1 b).trans hab.2))))
  refine escapeE2_of_supported_cross (mul_ne_zero (mul_ne_zero hW ha) hb) ?_ ?_ hcross
  · exact (vars_mul _ _).trans (union_subset
      (by simpa only [vars_neg] using (vars_mul _ _).trans (union_subset (hg φ) (hg ψ))) hl)
  · exact (vars_mul _ _).trans (union_subset
      ((vars_mul _ _).trans (union_subset
        ((vars_graphCross φ ψ 0).trans (by decide)) hab.1)) hab.2)

/-- The actual two-term form gives the corrected disjunction of literal E2 exits. -/
theorem two_term_escape [CharZero K] {P q r : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {φ ψ : K × K × K × K}
    (hψ : gdet ψ ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hqs : q.vars ⊆ {1,3,4,6}) (hrs : r.vars ⊆ {1,3,4,6})
    (he : P = mobGraph φ 0 5 * q * mobGraph φ 2 7 +
      mobGraph ψ 0 5 * r * mobGraph ψ 2 7) :
    EscapeE2_23_26 P ∨ EscapeE2_13_15 P := by
  by_cases hE : EscapeE2_23_26 P
  · exact Or.inl hE
  right
  obtain ⟨a, b, c, d, ha, hb, _, hd, has, hbs, hcs, hds, hsep⟩ :=
    exists_separated_of_rule hP hMA hvars hGA hψ hq hr hqs hrs he hE
  exact escapeE2_of_separated hMA
    (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide))
    hqs hrs ha hb hd has hbs hcs hds he hsep

end
end IntegrableSystems.CubeType.O2DirectPhase3.MiddleTwoTermEscape
