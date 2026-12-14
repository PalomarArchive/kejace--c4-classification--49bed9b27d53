/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.W2RootRigidBase
public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaAlg

/-!
# O2 Direct-Proof Phase 3 — `BranchBFactorRes`: the slice tools in a field with a derivation

Lane P13 (`docs/conjectures/o2-branchB-diag-type-factors.md` §2). The proof of Theorem 1 (a), (b) of
the note (`DiagTypeTripleProp K`) works in the residue field `L` of a divisor `{h = 0}` of the eleven
initial data, where `h` is an arbitrary irreducible polynomial, so the slice is not a substitution.
The tools `rrDel_of_zero`, `rrDel_of_moving` of `W2RootRigidBase` are stated in `K[z]` with a free
coordinate; here they are restated for pairs in any `K`-algebra, with "free of the coordinate"
replaced by "constant of a derivation `δ`". This module is a first step of the formalization of
`DiagTypeTripleProp K`; it does not prove that Prop.

* `resDel P u n d`: the homogenized discriminant `Δ_{u7}` of `P` at the six pairs other than `u, 7`,
  with values in any commutative `K`-algebra; `homog_bilin_res`: the bilinear expansion;
* `homog_seven_res`, `homog_root_of_cross`: a cross identity `Bᵢ Aⱼ − Bⱼ Aᵢ = 0` makes `(−Bᵢ : Aᵢ)` a
  root of the cube `j`;
* `resDel_of_zero` (tool (Z)): a vanishing upper vector gives `Δ_{u7} = 0` (in a domain);
* `der_homog_eq_zero`: the homogenization of `δ`-constant pairs is `δ`-constant;
* `resDel_of_moving` (tools (C) and (M)): if every pair other than slot `u` is `δ`-constant, the pair
  of slot `u` is not (its Wronskian `n δd − d δn` is nonzero), and a nonzero `δ`-constant pair `T` is a
  root of the cube, then `Δ_{u7} = 0`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. The discriminant `Δ_{u7}` on pairs in a `K`-algebra -/

section Ring

variable {A : Type*} [CommRing A] [Algebra K A]

/-- The pair vector with the slots `u` and `7` reset to `(0, 1)` (numerators). -/
def resN0 (u : Fin 8) (n : Fin 8 → A) : Fin 8 → A := update (update n u 0) 7 0
/-- The pair vector with the slots `u` and `7` reset to `(0, 1)` (denominators). -/
def resD0 (u : Fin 8) (d : Fin 8 → A) : Fin 8 → A := update (update d u 1) 7 1

/-- The homogenized discriminant `Δ_{u7} = αδ − βγ` of `P = α X_u X₇ + β X_u + γ X₇ + δ` at the six
pairs other than `u, 7`, with values in a commutative `K`-algebra. -/
def resDel (P : MvPolynomial (Fin 8) K) (u : Fin 8) (n d : Fin 8 → A) : A :=
  homog (evalP (rrAl P u)) (resN0 u n) (resD0 u d) *
      homog (evalP (rrDe P u)) (resN0 u n) (resD0 u d) -
    homog (evalP (rrBe P u)) (resN0 u n) (resD0 u d) *
      homog (evalP (rrGa P u)) (resN0 u n) (resD0 u d)

/-- **Bilinear expansion** in the slots `u` and `7`, over any commutative `K`-algebra. -/
theorem homog_bilin_res {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {u : Fin 8} (hu : u ≠ 7)
    (n d : Fin 8 → A) (a b m e : A) :
    homog (evalP P) (update (update n u a) 7 m) (update (update d u b) 7 e) =
      a * m * homog (evalP (rrAl P u)) (resN0 u n) (resD0 u d) +
      a * e * homog (evalP (rrBe P u)) (resN0 u n) (resD0 u d) +
      b * m * homog (evalP (rrGa P u)) (resN0 u n) (resD0 u d) +
      b * e * homog (evalP (rrDe P u)) (resN0 u n) (resD0 u d) := by
  have hA : (pderiv 7 P).degreeOf u ≤ 1 := (degreeOf_pderiv_le_self 7 u P).trans (hMA u)
  have hB : (evalVarZero 7 P).degreeOf u ≤ 1 := by
    rw [evalVarZero_eq_evalSetZero]; exact (degreeOf_evalSetZero_le _ _ _).trans (hMA u)
  have e1 : update (update n 7 (0 : A)) u 0 = resN0 u n := update_comm hu.symm 0 0 n
  have e2 : update (update d 7 (1 : A)) u 1 = resD0 u d := update_comm hu.symm 1 1 d
  rw [homog_slot (hMA 7), update_comm hu a 0 n, update_comm hu b 1 d, homog_slot hA, homog_slot hB,
    e1, e2]
  simp only [rrAl, rrBe, rrGa, rrDe]
  ring

/-- Affine dependence on the last pair: `homog (…, (m, e) at 7) = m · A + e · B`, where `A, B` are the
values at `(1, 0)` and `(0, 1)`. -/
theorem homog_seven_res {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (n d : Fin 8 → A) (m e : A) :
    homog (evalP P) (update n 7 m) (update d 7 e) =
      m * homog (evalP P) (update n 7 1) (update d 7 0) +
        e * homog (evalP P) (update n 7 0) (update d 7 1) := by
  rw [homog_slot (hMA 7), homog_slot (hMA 7) n d 1 0, homog_slot (hMA 7) n d 0 1]
  ring

/-- **The common root from a cross identity.** If the upper vector `(Bⱼ, Aⱼ)` of the pair vector
`(n, d)` is parallel to a vector `(Bᵢ, Aᵢ)`, then the pair `(−Bᵢ : Aᵢ)` is a root of the cube at
`(n, d)`. -/
theorem homog_root_of_cross {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {n d : Fin 8 → A}
    {Bi Ai : A}
    (h : Bi * homog (evalP P) (update n 7 1) (update d 7 0) -
      homog (evalP P) (update n 7 0) (update d 7 1) * Ai = 0) :
    homog (evalP P) (update n 7 (-Bi)) (update d 7 Ai) = 0 := by
  rw [homog_seven_res hMA]
  linear_combination -h

/-- **Tool (Z).** If the upper vector `(B, A)` of a pair vector vanishes, then `Δ_{u7} = 0` for every
slot `u ≠ 7` whose pair is nonzero. -/
theorem resDel_of_zero [IsDomain A] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {u : Fin 8}
    (hu : u ≠ 7) {n d : Fin 8 → A}
    (hB : homog (evalP P) (update n 7 0) (update d 7 1) = 0)
    (hA : homog (evalP P) (update n 7 1) (update d 7 0) = 0) (hne : ¬(n u = 0 ∧ d u = 0)) :
    resDel P u n d = 0 := by
  have e : ∀ m e', homog (evalP P) (update n 7 m) (update d 7 e') =
      homog (evalP P) (update (update n u (n u)) 7 m) (update (update d u (d u)) 7 e') := by
    intro m e'; rw [update_eq_self, update_eq_self]
  rw [e, homog_bilin_res hMA hu] at hB hA
  set al := homog (evalP (rrAl P u)) (resN0 u n) (resD0 u d)
  set be := homog (evalP (rrBe P u)) (resN0 u n) (resD0 u d)
  set ga := homog (evalP (rrGa P u)) (resN0 u n) (resD0 u d)
  set de := homog (evalP (rrDe P u)) (resN0 u n) (resD0 u d)
  have h1 : n u * (al * de - be * ga) = 0 := by linear_combination de * hA - ga * hB
  have h2 : d u * (al * de - be * ga) = 0 := by linear_combination -be * hA + al * hB
  show al * de - be * ga = 0
  by_cases hn : n u = 0
  · exact (mul_eq_zero.mp h2).resolve_left fun h ↦ hne ⟨hn, h⟩
  · exact (mul_eq_zero.mp h1).resolve_left hn

end Ring

/-! ## §2. Pairs in a field with a derivation -/

section Der

variable {L : Type*} [Field L] [Algebra K L]

/-- The homogenization of `δ`-constant pairs is `δ`-constant. -/
theorem der_homog_eq_zero (δ : Derivation K L L) (Q : (Fin 8 → K) → K) {n d : Fin 8 → L}
    (hn : ∀ j, δ (n j) = 0) (hd : ∀ j, δ (d j) = 0) : δ (homog Q n d) = 0 := by
  have hmem : homog Q n d ∈ FaceLemmaAux.constSubring (fun _ : Unit ↦ δ) := by
    unfold homog
    refine Subring.sum_mem _ fun S _ ↦ Subring.mul_mem _
      (FaceLemmaAux.algebraMap_mem_constSubring _ _) (Subring.mul_mem _ ?_ ?_)
    · exact Subring.prod_mem _ fun j _ ↦ fun _ ↦ hn j
    · exact Subring.prod_mem _ fun j _ ↦ Subring.sub_mem _ (fun _ ↦ hd j) (fun _ ↦ hn j)
  exact hmem ()

private theorem der_resN0 (δ : Derivation K L L) {u : Fin 8} {n : Fin 8 → L}
    (h : ∀ j, j ≠ u → j ≠ 7 → δ (n j) = 0) (j : Fin 8) : δ (resN0 u n j) = 0 := by
  unfold resN0
  by_cases h7 : j = 7
  · subst h7; rw [update_self, map_zero]
  · by_cases hu : j = u
    · subst hu; rw [update_of_ne h7, update_self, map_zero]
    · rw [update_of_ne h7, update_of_ne hu]; exact h j hu h7

private theorem der_resD0 (δ : Derivation K L L) {u : Fin 8} {d : Fin 8 → L}
    (h : ∀ j, j ≠ u → j ≠ 7 → δ (d j) = 0) (j : Fin 8) : δ (resD0 u d j) = 0 := by
  unfold resD0
  by_cases h7 : j = 7
  · subst h7; rw [update_self, Derivation.map_one_eq_zero]
  · by_cases hu : j = u
    · subst hu; rw [update_of_ne h7, update_self, Derivation.map_one_eq_zero]
    · rw [update_of_ne h7, update_of_ne hu]; exact h j hu h7

/-- **Tools (C) and (M).** Let every pair other than the slots `u, 7` be `δ`-constant, let the pair of
slot `u` move (`n_u δ(d_u) − d_u δ(n_u) ≠ 0`), and let a nonzero `δ`-constant pair `T` be a root of the
cube: `P(…, T) = 0`. Then `Δ_{u7} = 0` at the six other pairs. -/
theorem resDel_of_moving (δ : Derivation K L L) {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {u : Fin 8} (hu : u ≠ 7) {n d : Fin 8 → L} {Tn Td : L}
    (hn : ∀ j, j ≠ u → j ≠ 7 → δ (n j) = 0) (hd : ∀ j, j ≠ u → j ≠ 7 → δ (d j) = 0)
    (hTn : δ Tn = 0) (hTd : δ Td = 0) (hT : ¬(Tn = 0 ∧ Td = 0))
    (hmove : n u * δ (d u) - d u * δ (n u) ≠ 0)
    (h : homog (evalP P) (update n 7 Tn) (update d 7 Td) = 0) : resDel P u n d = 0 := by
  have e : homog (evalP P) (update n 7 Tn) (update d 7 Td) =
      homog (evalP P) (update (update n u (n u)) 7 Tn) (update (update d u (d u)) 7 Td) := by
    rw [update_eq_self, update_eq_self]
  rw [e, homog_bilin_res hMA hu] at h
  have fN := der_resN0 δ hn
  have fD := der_resD0 δ hd
  have fal := der_homog_eq_zero δ (evalP (rrAl P u)) fN fD
  have fbe := der_homog_eq_zero δ (evalP (rrBe P u)) fN fD
  have fga := der_homog_eq_zero δ (evalP (rrGa P u)) fN fD
  have fde := der_homog_eq_zero δ (evalP (rrDe P u)) fN fD
  set al := homog (evalP (rrAl P u)) (resN0 u n) (resD0 u d)
  set be := homog (evalP (rrBe P u)) (resN0 u n) (resD0 u d)
  set ga := homog (evalP (rrGa P u)) (resN0 u n) (resD0 u d)
  set de := homog (evalP (rrDe P u)) (resN0 u n) (resD0 u d)
  set E1 := Tn * al + Td * be with hE1
  set E0 := Tn * ga + Td * de with hE0
  have fE1 : δ E1 = 0 := by
    rw [hE1, map_add, Derivation.leibniz, Derivation.leibniz, fal, fbe, hTn, hTd]; simp
  have fE0 : δ E0 = 0 := by
    rw [hE0, map_add, Derivation.leibniz, Derivation.leibniz, fga, fde, hTn, hTd]; simp
  have r0 : n u * E1 + d u * E0 = 0 := by linear_combination h
  have r1 : δ (n u) * E1 + δ (d u) * E0 = 0 := by
    have := congrArg δ r0
    rw [map_add, Derivation.leibniz, Derivation.leibniz, fE1, fE0, map_zero] at this
    simp only [smul_eq_mul] at this
    linear_combination this
  have eE1 : E1 = 0 := (mul_eq_zero.mp (show (n u * δ (d u) - d u * δ (n u)) * E1 = 0 by
    linear_combination δ (d u) * r0 - d u * r1)).resolve_left hmove
  have eE0 : E0 = 0 := (mul_eq_zero.mp (show (n u * δ (d u) - d u * δ (n u)) * E0 = 0 by
    linear_combination -δ (n u) * r0 + n u * r1)).resolve_left hmove
  have k1 : Tn * (al * de - be * ga) = 0 := by linear_combination de * eE1 - be * eE0
  have k2 : Td * (al * de - be * ga) = 0 := by linear_combination -ga * eE1 + al * eE0
  show al * de - be * ga = 0
  by_cases hT0 : Tn = 0
  · exact (mul_eq_zero.mp k2).resolve_left fun h ↦ hT ⟨hT0, h⟩
  · exact (mul_eq_zero.mp k1).resolve_left hT0

end Der

end

end IntegrableSystems.CubeType.O2DirectPhase3
