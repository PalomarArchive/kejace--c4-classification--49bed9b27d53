/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.TwoTermPaths
public import IntegrableSystems.Classification.O2DirectPhase3.TwoGraphDecomposition

/-!
# Multiplicative separation of the two-term coefficients

The four-copy polynomial identity forces a nonzero ratio `r/q` to be a
product of rational functions on the pairs `{1,2}` and `{5,6}`. One
simultaneous nonzero evaluation protects all four coefficient copies;
specializing the last two pairs then gives an exact cleared identity.
This works over every infinite field and needs no degree bounds.

Composing with the actual four-path identity gives separation for an
agreeing two-term rule in characteristic zero outside `EscapeE2_23_26`.
This checks Step 3 of the reviewed private-graph Theorem B. The split
determinant calculation and final `EscapeE2_12_24` witness remain separate.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.TwoTermSeparation

open Function Finset MvPolynomial O2Direct TwoTermPaths
open MobiusGraphFactor O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- Left inverses on the supported four slots, not on the whole index set. -/
def backMap : Fin 4 → Fin 8 → Fin 8 :=
  ![![1, 2, 5, 6, 0, 0, 0, 0], ![1, 2, 0, 0, 5, 6, 0, 0],
    ![0, 0, 1, 2, 0, 0, 5, 6], ![0, 0, 0, 0, 1, 2, 5, 6]]

theorem rename_backMap (Q : MvPolynomial (Fin 8) K)
    (hs : Q.vars ⊆ {1, 2, 5, 6}) (c : Fin 4) :
    rename (backMap c) (rename (coeffMap c) Q) = Q := by
  rw [rename_rename, rename_eq_aeval]
  conv_rhs => rw [← aeval_X_left_apply Q]
  apply aeval_congr_vars
  intro i hi
  rcases (show i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6 by simpa using hs hi) with
    rfl | rfl | rfl | rfl <;> fin_cases c <;> rfl

theorem rename_coeffMap_ne {Q : MvPolynomial (Fin 8) K} (hQ : Q ≠ 0)
    (hs : Q.vars ⊆ {1, 2, 5, 6}) (c : Fin 4) : rename (coeffMap c) Q ≠ 0 := by
  exact fun hz ↦ hQ (by rw [← rename_backMap Q hs c, hz, map_zero])

theorem exists_protected_point [Infinite K] {q r : MvPolynomial (Fin 8) K}
    (hq : q ≠ 0) (hr : r ≠ 0) (hqs : q.vars ⊆ {1, 2, 5, 6})
    (hrs : r.vars ⊆ {1, 2, 5, 6}) :
    ∃ u : Fin 8 → K, ∀ c : Fin 4,
      eval u (rename (coeffMap c) q) ≠ 0 ∧ eval u (rename (coeffMap c) r) ≠ 0 := by
  have hn : (∏ c : Fin 4, rename (coeffMap c) q * rename (coeffMap c) r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun c _ ↦
      mul_ne_zero (rename_coeffMap_ne hq hqs c) (rename_coeffMap_ne hr hrs c))
  obtain ⟨u, hu⟩ := TwoGraphDecomposition.exists_eval_ne_zero hn
  exact ⟨u, by simpa only [map_prod, map_mul, Finset.prod_ne_zero_iff,
    Finset.mem_univ, forall_const, ne_eq, mul_eq_zero, not_or] using hu⟩

/-- Keep the first two pairs free and specialize the last two pairs. -/
def specVars (u : Fin 8 → K) : Fin 8 → MvPolynomial (Fin 8) K :=
  ![X 1, X 2, X 5, X 6, C (u 4), C (u 5), C (u 6), C (u 7)]

/-- A coefficient copy after specializing the last two variable pairs. -/
def specializedCopy (u : Fin 8 → K) (c : Fin 4) (Q : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K := aeval (specVars u) (rename (coeffMap c) Q)

/-- Evaluate the remaining free coordinates at their original values. -/
def evalSpecPoint (u : Fin 8 → K) : Fin 8 → K :=
  ![0, u 0, u 1, 0, 0, u 2, u 3, 0]

theorem eval_specVars (u : Fin 8 → K) (F : MvPolynomial (Fin 8) K) :
    eval (evalSpecPoint u) (aeval (specVars u) F) = eval u F := by
  change aeval (evalSpecPoint u) (aeval (specVars u) F) = aeval u F
  rw [comp_aeval_apply]
  congr 1
  ext i
  fin_cases i <;> simp [specVars, evalSpecPoint]

theorem specializedCopy_ne (u : Fin 8 → K) (c : Fin 4) (Q : MvPolynomial (Fin 8) K)
    (h : eval u (rename (coeffMap c) Q) ≠ 0) : specializedCopy u c Q ≠ 0 := by
  exact fun hz ↦ h (by rw [← eval_specVars u (rename (coeffMap c) Q),
    ← specializedCopy, hz, map_zero])

theorem specializedCopy_zero (u : Fin 8 → K) (Q : MvPolynomial (Fin 8) K)
    (hs : Q.vars ⊆ {1, 2, 5, 6}) : specializedCopy u 0 Q = Q := by
  rw [specializedCopy, aeval_rename]
  conv_rhs => rw [← aeval_X_left_apply Q]
  apply aeval_congr_vars
  intro i hi
  rcases (show i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6 by simpa using hs hi) with
    rfl | rfl | rfl | rfl <;> rfl

/-- Supports of the original, left, right and constant specialized copies. -/
def copyVars : Fin 4 → Finset (Fin 8) := ![{1, 2, 5, 6}, {1, 2}, {5, 6}, ∅]

theorem vars_specializedCopy (u : Fin 8 → K) (Q : MvPolynomial (Fin 8) K)
    (hs : Q.vars ⊆ {1, 2, 5, 6}) (c : Fin 4) :
    (specializedCopy u c Q).vars ⊆ copyVars c := by
  rw [specializedCopy, aeval_rename]
  rw [aeval_eq_bind₁]
  intro j hj
  obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.mp (vars_bind₁ _ _ hj)
  rcases (show i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6 by simpa using hs hi) with
    rfl | rfl | rfl | rfl <;> fin_cases c <;>
    simp_all [specVars, coeffMap, copyVars, Function.comp_def]

/-- The four-copy identity separates a nonzero ratio into two disjoint pair factors. -/
theorem exists_separated [Infinite K] {q r : MvPolynomial (Fin 8) K}
    (hq : q ≠ 0) (hr : r ≠ 0) (hqs : q.vars ⊆ {1, 2, 5, 6})
    (hrs : r.vars ⊆ {1, 2, 5, 6}) (hf : functionalCross q r = 0) :
    ∃ a b c d : MvPolynomial (Fin 8) K,
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      a.vars ⊆ {1, 2} ∧ b.vars ⊆ {1, 2} ∧
      c.vars ⊆ {5, 6} ∧ d.vars ⊆ {5, 6} ∧ r * b * d = q * a * c := by
  obtain ⟨u, hu⟩ := exists_protected_point hq hr hqs hrs
  refine ⟨specializedCopy u 1 r * specializedCopy u 3 q,
    specializedCopy u 1 q * specializedCopy u 3 r,
    specializedCopy u 2 r, specializedCopy u 2 q,
    mul_ne_zero (specializedCopy_ne u 1 r (hu 1).2)
      (specializedCopy_ne u 3 q (hu 3).1),
    mul_ne_zero (specializedCopy_ne u 1 q (hu 1).1)
      (specializedCopy_ne u 3 r (hu 3).2),
    specializedCopy_ne u 2 r (hu 2).2, specializedCopy_ne u 2 q (hu 2).1,
    (vars_mul _ _).trans (union_subset (vars_specializedCopy u r hrs 1)
      ((vars_specializedCopy u q hqs 3).trans (empty_subset _))),
    (vars_mul _ _).trans (union_subset (vars_specializedCopy u q hqs 1)
      ((vars_specializedCopy u r hrs 3).trans (empty_subset _))),
    vars_specializedCopy u r hrs 2, vars_specializedCopy u q hqs 2, ?_⟩
  have hx := congrArg (aeval (specVars u)) hf
  simp only [functionalCross, map_sub, map_mul, map_zero] at hx
  change specializedCopy u 0 r * specializedCopy u 3 r *
      specializedCopy u 1 q * specializedCopy u 2 q -
    specializedCopy u 1 r * specializedCopy u 2 r *
      specializedCopy u 0 q * specializedCopy u 3 q = 0 at hx
  rw [specializedCopy_zero u r hrs, specializedCopy_zero u q hqs] at hx
  linear_combination hx

/-- Separation for the coefficients of the actual agreeing two-term rule. -/
theorem exists_separated_of_rule [CharZero K] {P q r : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {φ ψ : K × K × K × K}
    (hψ : gdet ψ ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hqs : q.vars ⊆ {1, 2, 5, 6}) (hrs : r.vars ⊆ {1, 2, 5, 6})
    (he : P = mobGraph φ 0 4 * q * mobGraph φ 3 7 +
      mobGraph ψ 0 4 * r * mobGraph ψ 3 7) (hE : ¬ EscapeE2_23_26 P) :
    ∃ a b c d : MvPolynomial (Fin 8) K,
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      a.vars ⊆ {1, 2} ∧ b.vars ⊆ {1, 2} ∧
      c.vars ⊆ {5, 6} ∧ d.vars ⊆ {5, 6} ∧ r * b * d = q * a * c := by
  exact exists_separated hq hr hqs hrs
    (functionalCross_eq_zero hP hMA hvars hGA hψ hq hqs hrs he hE)

end
end IntegrableSystems.CubeType.O2DirectPhase3.TwoTermSeparation
