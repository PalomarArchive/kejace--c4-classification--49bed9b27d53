/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagTypeCases
public import IntegrableSystems.Classification.O2DirectPhase3.BranchBFactor

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagType`: `DiagTypeTripleProp K` in characteristic zero

Lane P15. **Theorem 1 (a), (b)** of `docs/conjectures/o2-branchB-diag-type-factors.md`, kernel-checked:
for an irreducible, full-support, multi-affine, generically agreeing rule `P` over a field of
characteristic zero and an irreducible template `η` that involves both diagonal variables and has one
of the six diagonal types, `η(X₀,X₁,X₂) ∣ D₄` and `η(X₀,X₁,X₂)`, `η(X₀,X₁,X₃)`, `η(X₀,X₂,X₃)` divide
`D₅` (`diagTypeTriple : DiagTypeTripleProp K`).

Proof: for each placement `h` of the template in the eleven initial coordinates, the residue field
of `{h = 0}` is a divisor context (`DiagTypeAux.ofTemplate`); the seven transfers and the two
rigidity slices are `DiagTypeAux.DivCtx.c6_c4`, …, `rigid_c6_d5`. With Theorem 1 (c)
(`diagFactor_of_tripleDvd`) this gives `diagFactor_of_diagTypeFactor'`: in characteristic zero a
diagonal-type factor is a Möbius graph.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux

noncomputable section

universe u

/-- A divisor context for every injective placement of an irreducible template. -/
theorem DiagTypeAux.withCtx {K : Type u} [Field K] [CharZero K] {η : MvPolynomial (Fin 3) K}
    (hη : Irreducible η) (h1 : (1 : Fin 3) ∈ η.vars) (h2 : (2 : Fin 3) ∈ η.vars)
    (f : Fin 3 → Fin 11) (hf : Injective f) {goal : Prop}
    (H : ∀ (L : Type u) [Field L] [Algebra K L] [CharZero L] (C : DivCtx K L), C.f = f →
      C.η = η → goal) : goal := by
  have hp : Prime (rename f η) :=
    prime_rename_of_injective hf (UniqueFactorizationMonoid.irreducible_iff_prime.mp hη)
  have : (Ideal.span {rename f η}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have := charZero_resF (Ideal.span {rename f η})
  exact H _ (ofTemplate f hf η hη h1 h2) rfl rfl

/-- **Theorem 1 (a), (b) of the note** (`DiagTypeTripleProp K`), in characteristic zero. -/
theorem diagTypeTriple {K : Type u} [Field K] [CharZero K] : DiagTypeTripleProp K := by
  intro P hirr hMA hvars hGA η hη h1 h2 hD
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hP : RuleHyp P := ⟨hirr, hMA, hvars, hGA⟩
  have hC4 : rename tC4 η ∣ splitDet P 4 := by
    rcases hD with h | h | h | h | h | h
    · exact h
    · exact withCtx hη h1 h2 ![0, 1, 3] (by decide) fun L _ _ _ C hf hc ↦ by
        subst hc; exact C.c5_c4 hP hf h
    · exact withCtx hη h1 h2 ![0, 2, 3] (by decide) fun L _ _ _ C hf hc ↦ by
        subst hc; exact C.c6_c4 hP hf h
    · exact withCtx hη h1 h2 ![3, 6, 8] (by decide) fun L _ _ _ C hf hc ↦ by
        subst hc; exact C.p4_c4 hP hf h
    · exact withCtx hη h1 h2 ![2, 5, 8] (by decide) fun L _ _ _ C hf hc ↦ by
        subst hc; exact C.p5_c4 hP hf h
    · exact withCtx hη h1 h2 ![1, 5, 6] (by decide) fun L _ _ _ C hf hc ↦ by
        subst hc; exact C.p6_c4 hP hf h
  have hC6 : rename tC6 η ∣ splitDet P 6 :=
    withCtx hη h1 h2 ![0, 2, 3] (by decide) fun L _ _ _ C hf hc ↦ by
      subst hc; exact C.c4_c6 hP hf hC4
  have hC5 : rename tC5 η ∣ splitDet P 5 :=
    withCtx hη h1 h2 ![0, 1, 3] (by decide) fun L _ _ _ C hf hc ↦ by
      subst hc; exact C.c4_c5 hP hf hC4
  have hR1 : rename tC4 η ∣ splitDet P 5 :=
    withCtx hη h1 h2 ![0, 1, 2] (by decide) fun L _ _ _ C hf hc ↦ by
      subst hc; exact C.rigid_c4_d5 hP hf hC4
  have hR2 : rename tC6 η ∣ splitDet P 5 :=
    withCtx hη h1 h2 ![0, 3, 4] (by decide) fun L _ _ _ C hf hc ↦ by
      subst hc; exact C.rigid_c6_d5 hP hf hC6
  exact ⟨hC4, hR1, hC5, hR2⟩

/-- In characteristic zero, a diagonal-type factor of an irreducible, full-support, multi-affine,
generically agreeing rule gives a diagonal factor (a Möbius graph on the slots `(1, 2)` dividing
`D₄`). -/
theorem diagFactor_of_diagTypeFactor' {K : Type u} [Field K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) (h : DiagTypeFactor P) :
    DiagFactor P :=
  diagFactor_of_diagTypeFactor diagTypeTriple hirr hMA hvars hGA h

/-- `BranchBDiagFactorProp K` from the open type-F part alone, in characteristic zero. -/
theorem branchBDiagFactor_of_faceType {K : Type u} [Field K] [CharZero K]
    (hF : BranchBFaceTypeProp K) : BranchBDiagFactorProp K :=
  branchBDiagFactor_of_parts diagTypeTriple hF

end

end IntegrableSystems.CubeType.O2DirectPhase3
