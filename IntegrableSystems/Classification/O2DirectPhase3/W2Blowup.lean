module

public import IntegrableSystems.Classification.O2DirectPhase3.W2BlowupCaseJ

/-!
# Phase 3 (`W2Blowup`): `MemW2 P → ParityRankLE2 P`, reduced to an exact named open Prop

Status (honest): the Case-J space (`IsW2CaseJ`, 16-dimensional) is closed in `W2BlowupCaseJ`.
The remaining Branch 1 (subcases 1a/1b) and Branch 2 (eight cases) of the 3-vertex blowup are
NOT formalized: `scripts/cas/o2-direct-p3/verify_w2_branch2_all8.py` is a print-only blueprint
(its only computation is the identity `r₁B₁ + r₂B₂ - r₃(B₁+B₂) = B₁(r₁-r₃) + B₂(r₂-r₃)`), and
`docs/conjectures/o2-direct-phase3.md` records that the 4-cube dominance arguments were never
written rigorously. We therefore isolate exactly what is missing as `W2NonCaseJClosure`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist CornerReversal ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- **Exact open obligation** (Branch 1 subcases 1a/1b and Branch 2 of the 3-vertex blowup):
every irreducible, full-support, multi-affine, generically agreeing `P ∈ W₂` that is not of
Case-J form has `ParityRankLE2 P`. -/
def W2NonCaseJClosure (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → MemW2 P → ¬ IsW2CaseJ P → ParityRankLE2 P

/-- `MemW2 P → ParityRankLE2 P`, conditional on `W2NonCaseJClosure`; Case J is unconditional. -/
theorem parityRankLE2_of_mem_W2 [Infinite K] (h : W2NonCaseJClosure K)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) (hW : MemW2 P) :
    ParityRankLE2 P := by
  by_cases hJ : IsW2CaseJ P
  · exact parityRankLE2_of_isW2CaseJ hirr hMA hvars hGA hJ
  · exact h P hirr hMA hvars hGA hW hJ

theorem o2TriRankLE2_of_mem_W2 [Infinite K] (h : W2NonCaseJClosure K)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) (hW : MemW2 P) :
    O2TriRankLE2 P :=
  Or.inl (parityRankLE2_of_mem_W2 h hirr hMA hvars hGA hW)

end

end IntegrableSystems.CubeType.O2DirectPhase3
