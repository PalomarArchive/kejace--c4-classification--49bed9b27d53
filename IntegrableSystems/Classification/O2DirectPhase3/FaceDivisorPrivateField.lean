/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DerivationAdjoin
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorContext

/-!
# The actual private-variable field on a first-face divisor

For any divisor context `C : FaceDivisor.Context K L` with `C.h.vars ⊆ {0, 1, 2, 5}`
(no rationality or multi-affinity assumption on `C.h`), the four face coordinates
`x, x1, x2, x12` generate an intermediate field `C.faceField : IntermediateField K L`,
and the three private coordinates `x4, x14, x24` of lower cube `c124` (index `1`)
are algebraically independent over `C.faceField` in characteristic zero.

Furthermore, for any multi-affine `P : MvPolynomial (Fin 8) K` over an infinite field `K`,
the lower root `C.root P 1` lies in
`IntermediateField.adjoin C.faceField (Set.range C.lowerOnePrivate)`, with an explicit
polynomial numerator/denominator representation over `C.faceField` (and a nonzero-denominator
quotient pair, taking `(0, 1)` if the lower slope vanishes).

This formalizes the field representation used in Lemmas 1 and 6 of the completed review
`docs/research/rounds/o2-algebraic-descent-specialization-20261201`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux
open IntegrableSystems.CubeType.O2DirectPhase3.DerivationAdjoin

noncomputable section

namespace Context

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (C : Context K L)

/-- The four initial coordinates `{x, x1, x2, x12}` of the first face. -/
def faceCoordinates : Fin 4 → L :=
  ![C.ψ (X 0), C.ψ (X 1), C.ψ (X 2), C.ψ (X 5)]

/-- The intermediate field generated over `K` by the four face coordinates. -/
def faceField : IntermediateField K L :=
  IntermediateField.adjoin K (Set.range C.faceCoordinates)

/-- The three private coordinates `{x4, x14, x24}` of lower cube `c124` (index `1`). -/
def lowerOnePrivate : Fin 3 → L :=
  ![C.ψ (X 4), C.ψ (X 7), C.ψ (X 9)]

/-- The raw indices of the three private coordinates of lower cube `1`. -/
private def lowerOnePrivateIdx : Fin 3 → Fin 11 := ![4, 7, 9]

/-- The partial derivatives `C.D 4`, `C.D 7`, `C.D 9` in the three private coordinates. -/
def lowerOnePrivateDeriv : Fin 3 → Derivation K L L :=
  fun i ↦ C.D (lowerOnePrivateIdx i)

theorem mem_faceField_coord (j : Fin 4) : C.faceCoordinates j ∈ C.faceField :=
  IntermediateField.subset_adjoin K (Set.range C.faceCoordinates) ⟨j, rfl⟩

private theorem lowerOnePrivateIdx_notMem_vars (hs : C.h.vars ⊆ {0, 1, 2, 5}) (i : Fin 3) :
    lowerOnePrivateIdx i ∉ C.h.vars := by
  intro hm
  have hmem := hs hm
  fin_cases i <;> simp [lowerOnePrivateIdx] at hmem

/-- Each private partial derivative kills every face coordinate. -/
theorem lowerOnePrivateDeriv_faceCoordinates (hs : C.h.vars ⊆ {0, 1, 2, 5})
    (i : Fin 3) (j : Fin 4) :
    C.lowerOnePrivateDeriv i (C.faceCoordinates j) = 0 := by
  have hw := C.lowerOnePrivateIdx_notMem_vars hs i
  fin_cases i <;>
    (simp [lowerOnePrivateIdx] at hw
     fin_cases j <;> simp [lowerOnePrivateDeriv, lowerOnePrivateIdx, faceCoordinates, C.D_X hw])

/-- Each private partial derivative kills every element of `C.faceField`. -/
theorem lowerOnePrivateDeriv_faceField (hs : C.h.vars ⊆ {0, 1, 2, 5})
    (i : Fin 3) {x : L} (hx : x ∈ C.faceField) :
    C.lowerOnePrivateDeriv i x = 0 := by
  refine zero_on_adjoin (C.lowerOnePrivateDeriv i) ?_ hx
  rintro _ ⟨j, rfl⟩
  exact C.lowerOnePrivateDeriv_faceCoordinates hs i j

/-- The three private partial derivatives have the identity Jacobian on `C.lowerOnePrivate`. -/
theorem lowerOnePrivateDeriv_lowerOnePrivate (hs : C.h.vars ⊆ {0, 1, 2, 5})
    (i j : Fin 3) :
    C.lowerOnePrivateDeriv i (C.lowerOnePrivate j) = if j = i then 1 else 0 := by
  have hw := C.lowerOnePrivateIdx_notMem_vars hs i
  fin_cases i <;>
    (simp [lowerOnePrivateIdx] at hw
     fin_cases j <;> simp [lowerOnePrivateDeriv, lowerOnePrivateIdx, lowerOnePrivate, C.D_X hw])

/-- Triangularity of the private Jacobian on `[0, 1, 2]`. -/
theorem lowerOnePrivate_tri (hs : C.h.vars ⊆ {0, 1, 2, 5}) :
    TriOK C.lowerOnePrivateDeriv C.lowerOnePrivate [0, 1, 2] := by
  simp only [triOK_cons, triOK_nil, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · simp [C.lowerOnePrivateDeriv_lowerOnePrivate hs]
  · rintro j (rfl | rfl) <;> simp [C.lowerOnePrivateDeriv_lowerOnePrivate hs]
  · simp [C.lowerOnePrivateDeriv_lowerOnePrivate hs]
  · rintro j rfl; simp [C.lowerOnePrivateDeriv_lowerOnePrivate hs]
  · simp [C.lowerOnePrivateDeriv_lowerOnePrivate hs]
  · intro j hj; cases hj

/-- **Algebraic independence of the three private coordinates over `C.faceField`.**
Uses the actual derivations `C.D 4`, `C.D 7`, `C.D 9`, which kill the four face generators
and have identity Jacobian on `C.lowerOnePrivate`. -/
theorem lowerOnePrivate_algebraicIndependent [CharZero L]
    (hs : C.h.vars ⊆ {0, 1, 2, 5}) :
    AlgebraicIndependent C.faceField C.lowerOnePrivate := by
  refine algebraicIndependent_adjoin_of_tri C.lowerOnePrivateDeriv
    (Set.range C.faceCoordinates) ?_ C.lowerOnePrivate [0, 1, 2] (by decide)
    (fun i ↦ by fin_cases i <;> decide) (C.lowerOnePrivate_tri hs)
  rintro i _ ⟨j, rfl⟩
  exact C.lowerOnePrivateDeriv_faceCoordinates hs i j

/-- Substitution sending the first seven slots of lower cube `1` (`faceMap 1`) to either
a `C.faceField` constant (for face coordinates `0, 1, 2, 5`) or a private indeterminate
`X 0, X 1, X 2` (for private coordinates `4, 7, 9`), and slot `7` to `0`. -/
def lowerOneCoordPoly : Fin 8 → MvPolynomial (Fin 3) C.faceField :=
  ![MvPolynomial.C ⟨C.faceCoordinates 0, C.mem_faceField_coord 0⟩,
    MvPolynomial.C ⟨C.faceCoordinates 1, C.mem_faceField_coord 1⟩,
    MvPolynomial.C ⟨C.faceCoordinates 2, C.mem_faceField_coord 2⟩,
    X 0,
    MvPolynomial.C ⟨C.faceCoordinates 3, C.mem_faceField_coord 3⟩,
    X 1,
    X 2,
    0]

/-- View a lower-cube-1 polynomial `G` (not using slot `7`) as a polynomial in the three
private variables over `C.faceField`. -/
def lowerOnePoly (G : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 3) C.faceField :=
  MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap K C.faceField)) C.lowerOneCoordPoly G

/-- Evaluating `C.lowerOnePoly G` at `C.lowerOnePrivate` recovers `C.ψ (rename (faceMap 1) G)`
whenever `7 ∉ G.vars`. -/
theorem aeval_lowerOnePoly {G : MvPolynomial (Fin 8) K} (hG7 : (7 : Fin 8) ∉ G.vars) :
    aeval C.lowerOnePrivate (C.lowerOnePoly G) = C.ψ (rename (faceMap 1) G) := by
  have hL : aeval C.lowerOnePrivate (C.lowerOnePoly G) =
      aeval (fun k ↦ aeval C.lowerOnePrivate (C.lowerOneCoordPoly k)) G := by
    rw [lowerOnePoly, ← AlgHom.coe_toRingHom, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]
    congr 1
    ext c
    simp
  have hR : C.ψ (rename (faceMap 1) G) = aeval (fun k ↦ C.ψ (X (faceMap 1 k))) G := by
    change (C.ψ.comp (rename (faceMap 1))) G = aeval (fun k ↦ C.ψ (X (faceMap 1 k))) G
    congr 1
    exact MvPolynomial.algHom_ext fun k ↦ by simp
  rw [hL, hR]
  refine aeval_congr_vars fun k hk ↦ ?_
  have hk7 : k ≠ 7 := fun e ↦ hG7 (e ▸ hk)
  fin_cases k
  · simp [lowerOneCoordPoly, faceCoordinates, faceMap]
  · simp [lowerOneCoordPoly, faceCoordinates, faceMap]
  · simp [lowerOneCoordPoly, faceCoordinates, faceMap]
  · simp [lowerOneCoordPoly, lowerOnePrivate, faceMap]
  · simp [lowerOneCoordPoly, faceCoordinates, faceMap]
  · simp [lowerOneCoordPoly, lowerOnePrivate, faceMap]
  · simp [lowerOneCoordPoly, lowerOnePrivate, faceMap]
  · exact (hk7 rfl).elim

/-- The lower slope `C.aL P 1` is the evaluation of a polynomial over `C.faceField` at
`C.lowerOnePrivate`. -/
theorem aL_one_eq_aeval [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    C.aL P 1 = aeval C.lowerOnePrivate (C.lowerOnePoly (pderiv 7 P)) := by
  rw [aL, lowerA_eq_rename hMA,
    C.aeval_lowerOnePoly (notMem_vars_pderiv_of_deg_le_one (hMA 7))]

/-- The lower constant term `C.bL P 1` is the evaluation of a polynomial over `C.faceField` at
`C.lowerOnePrivate`. -/
theorem bL_one_eq_aeval [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    C.bL P 1 = aeval C.lowerOnePrivate (C.lowerOnePoly (evalVarZero 7 P)) := by
  rw [bL, lowerB_eq_rename hMA,
    C.aeval_lowerOnePoly (notMem_vars_evalVarZero 7 P)]

/-- Explicit numerator/denominator formula for `C.root P 1` in terms of polynomials over
`C.faceField` evaluated at `C.lowerOnePrivate`. Holds even if `C.aL P 1 = 0`. -/
theorem root_one_eq_aeval_lowerOnePoly_div [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) :
    C.root P 1 =
      aeval C.lowerOnePrivate (-C.lowerOnePoly (evalVarZero 7 P)) /
        aeval C.lowerOnePrivate (C.lowerOnePoly (pderiv 7 P)) := by
  rw [root, map_neg, C.bL_one_eq_aeval hMA, C.aL_one_eq_aeval hMA]

/-- **Membership of `C.root P 1` in the private-variable field over `C.faceField`.**
Holds without assuming that the lower slope `C.aL P 1` is nonzero. -/
theorem root_one_mem_adjoin_lowerOnePrivate [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) :
    C.root P 1 ∈ IntermediateField.adjoin C.faceField (Set.range C.lowerOnePrivate) := by
  rw [IntermediateField.mem_adjoin_range_iff]
  exact ⟨-C.lowerOnePoly (evalVarZero 7 P), C.lowerOnePoly (pderiv 7 P),
    C.root_one_eq_aeval_lowerOnePoly_div hMA⟩

/-- **Quotient representation of `C.root P 1` over `C.faceField` with nonzero denominator.**
If the lower slope vanishes, `C.root P 1 = 0` and the pair `(0, 1)` represents it. -/
theorem root_one_exists_quotient_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) :
    ∃ a b : MvPolynomial (Fin 3) C.faceField,
      aeval C.lowerOnePrivate b ≠ 0 ∧
        C.root P 1 = aeval C.lowerOnePrivate a / aeval C.lowerOnePrivate b := by
  by_cases ha : C.aL P 1 = 0
  · refine ⟨0, 1, by simp, ?_⟩
    simp [root, ha]
  · refine ⟨-C.lowerOnePoly (evalVarZero 7 P), C.lowerOnePoly (pderiv 7 P), ?_,
      C.root_one_eq_aeval_lowerOnePoly_div hMA⟩
    rwa [← C.aL_one_eq_aeval hMA]

/-- **Combined private-variable field representation for lower cube `1`.**
Proves both algebraic independence of `C.lowerOnePrivate` over `C.faceField` and
membership (with nonzero-denominator quotient representation) of `C.root P 1` in
`IntermediateField.adjoin C.faceField (Set.range C.lowerOnePrivate)`. -/
theorem lowerOnePrivate_field_rep [Infinite K] [CharZero L]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hs : C.h.vars ⊆ {0, 1, 2, 5}) :
    AlgebraicIndependent C.faceField C.lowerOnePrivate ∧
      C.root P 1 ∈ IntermediateField.adjoin C.faceField (Set.range C.lowerOnePrivate) ∧
      ∃ a b : MvPolynomial (Fin 3) C.faceField,
        aeval C.lowerOnePrivate b ≠ 0 ∧
          C.root P 1 = aeval C.lowerOnePrivate a / aeval C.lowerOnePrivate b :=
  ⟨C.lowerOnePrivate_algebraicIndependent hs,
    C.root_one_mem_adjoin_lowerOnePrivate hMA,
    C.root_one_exists_quotient_ne_zero hMA⟩

end Context

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
