/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.TwoTermSeparation
public import IntegrableSystems.Classification.O2DirectPhase3.TwoTermDeterminants

/-!
# The actual two-term rule gives an E2 escape

The separated coefficient identity gives a logarithmic derivative cross
identity. The explicit D2 and D4 formulas then produce a nonzero-denominator
fraction supported in {0,1,2,4}, compressed into the literal E2_12_24 witness.

For an irreducible full-support multiaffine agreeing two-term rule in
characteristic zero, the conclusion is E2_23_26 or E2_12_24. Algebraic
closure, face-factor hypotheses and invertibility of the first graph are
not needed. This checks the corrected private-graph Theorem B endpoint.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.TwoTermEscape

open Function Finset MvPolynomial O2Direct O2DirectPhase2
open MobiusGraphFactor TwoTermSeparation TwoTermDeterminants
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

theorem logarithmic_cross (j : Fin 8) {q r a b c d : MvPolynomial (Fin 8) K}
    (hd : d ≠ 0) (hcj : pderiv j c = 0) (hdj : pderiv j d = 0)
    (he : r * b * d = q * a * c) :
    q * r * (b * pderiv j a - a * pderiv j b) =
      a * b * (q * pderiv j r - r * pderiv j q) := by
  have hD := congrArg (pderiv j) he
  simp only [pderiv_mul, hcj, hdj, mul_zero, add_zero] at hD
  apply mul_right_cancel₀ hd
  linear_combination -q * a * hD + (q * pderiv j a + a * pderiv j q) * he

theorem vars_graphCross (φ ψ : K × K × K × K) (i : Fin 8) :
    (graphCross φ ψ i).vars ⊆ {i} := by
  have hlin (a b : K) : (C a * X i + C b : MvPolynomial (Fin 8) K).vars ⊆ {i} :=
    (vars_add_subset _ _).trans (union_subset
      ((vars_mul _ _).trans (by simp)) (by simp))
  exact (vars_sub_subset _).trans (union_subset
    ((vars_mul _ _).trans (union_subset (hlin _ _) (hlin _ _)))
    ((vars_mul _ _).trans (union_subset (hlin _ _) (hlin _ _))))

private def compress12 : Fin 8 → Fin 4 := ![0, 1, 2, 0, 3, 0, 0, 0]

private theorem rename_compress12 (Q : MvPolynomial (Fin 8) K)
    (hs : Q.vars ⊆ {0, 1, 2, 4}) :
    rename face12LoMap (rename compress12 Q) = Q := by
  rw [rename_rename, rename_eq_aeval]
  conv_rhs => rw [← aeval_X_left_apply Q]
  apply aeval_congr_vars
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 by simpa using hs hi) with
    rfl | rfl | rfl | rfl <;> rfl

theorem escapeE2_of_supported_cross {P n d : MvPolynomial (Fin 8) K}
    (hd : d ≠ 0) (hns : n.vars ⊆ {0, 1, 2, 4}) (hds : d.vars ⊆ {0, 1, 2, 4})
    (he : splitDet P 2 * d = splitDet P 4 * n) : EscapeE2_12_24 P := by
  refine ⟨rename compress12 n, rename compress12 d,
    fun hz ↦ hd (by rw [← rename_compress12 d hds, hz, map_zero]), ?_⟩
  simpa only [rename_compress12 d hds, rename_compress12 n hns] using he

theorem escapeE2_of_separated {P q r a b c d : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hD4 : splitDet P 4 ≠ 0)
    (hqs : q.vars ⊆ {1, 2, 5, 6}) (hrs : r.vars ⊆ {1, 2, 5, 6})
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (has : a.vars ⊆ {1, 2}) (hbs : b.vars ⊆ {1, 2})
    (hcs : c.vars ⊆ {5, 6}) (hds : d.vars ⊆ {5, 6})
    {φ ψ : K × K × K × K}
    (he : P = mobGraph φ 0 4 * q * mobGraph φ 3 7 +
      mobGraph ψ 0 4 * r * mobGraph ψ 3 7)
    (hsep : r * b * d = q * a * c) : EscapeE2_12_24 P := by
  have hW : graphCross φ ψ 0 ≠ 0 := by
    intro hz
    apply hD4
    rw [splitDet_four hMA hqs hrs he, hz]
    ring
  have hlog := logarithmic_cross 2 hd
    (pderiv_eq_zero_of_notMem_vars (fun hm ↦
      (by decide : (2 : Fin 8) ∉ ({5, 6} : Finset (Fin 8))) (hcs hm)))
    (pderiv_eq_zero_of_notMem_vars (fun hm ↦
      (by decide : (2 : Fin 8) ∉ ({5, 6} : Finset (Fin 8))) (hds hm))) hsep
  have hcross : splitDet P 2 * (graphCross φ ψ 0 * a * b) =
      splitDet P 4 * (-(mobGraph φ 0 4 * mobGraph ψ 0 4) *
        (b * pderiv 2 a - a * pderiv 2 b)) := by
    rw [splitDet_two hMA hqs hrs he, splitDet_four hMA hqs hrs he]
    linear_combination -graphCross φ ψ 3 * mobGraph φ 0 4 *
      mobGraph ψ 0 4 * graphCross φ ψ 0 * hlog
  have hab : a.vars ⊆ ({0, 1, 2, 4} : Finset (Fin 8)) ∧
      b.vars ⊆ ({0, 1, 2, 4} : Finset (Fin 8)) :=
    ⟨has.trans (by decide), hbs.trans (by decide)⟩
  have hg (g : K × K × K × K) :
      (mobGraph g 0 4).vars ⊆ ({0, 1, 2, 4} : Finset (Fin 8)) :=
    (vars_mobGraphGen_subset g 0 4).trans (by decide)
  have hl : (b * pderiv 2 a - a * pderiv 2 b).vars ⊆
      ({0, 1, 2, 4} : Finset (Fin 8)) :=
    (vars_sub_subset _).trans (union_subset
      ((vars_mul _ _).trans (union_subset hab.2 ((vars_pderiv_subset 2 a).trans hab.1)))
      ((vars_mul _ _).trans (union_subset hab.1 ((vars_pderiv_subset 2 b).trans hab.2))))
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
    (hqs : q.vars ⊆ {1, 2, 5, 6}) (hrs : r.vars ⊆ {1, 2, 5, 6})
    (he : P = mobGraph φ 0 4 * q * mobGraph φ 3 7 +
      mobGraph ψ 0 4 * r * mobGraph ψ 3 7) :
    EscapeE2_23_26 P ∨ EscapeE2_12_24 P := by
  by_cases hE : EscapeE2_23_26 P
  · exact Or.inl hE
  right
  obtain ⟨a, b, c, d, ha, hb, _, hd, has, hbs, hcs, hds, hsep⟩ :=
    exists_separated_of_rule hP hMA hvars hGA hψ hq hr hqs hrs he hE
  exact escapeE2_of_separated hMA
    (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide))
    hqs hrs ha hb hd has hbs hcs hds he hsep

end
end IntegrableSystems.CubeType.O2DirectPhase3.TwoTermEscape
