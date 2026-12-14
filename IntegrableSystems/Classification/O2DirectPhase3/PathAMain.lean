/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.Phase3FaceObligation
public import IntegrableSystems.Classification.CubeTypeO2Thm5Statement

/-!
# Independent O2 Path A: the full O2 statement modulo the face-type input

`o2_main_decl_of_faceType` derives the exact statement of `O2MainProof.o2_main_decl`
(coverage and sufficiency, soundness, and separation for `O2List IrrList` with the relation
`O2SepAssembly.O2Rel`) from the single open hypothesis `BranchBFaceTypeProp K`.

The import closure of this module contains `CubeTypeO2Thm5Statement` (the class-form assembly
`o2_main_decl_irrClass`) and the independent Path A modules. It contains no module of the
original proof: no `CubeTypeO2MainProof`, no `CubeTypeO2Thm5*` or `CubeTypeO2Thm12*` proof module,
no `JetHierarchy`, no `CubeTypeO2ConjSProof` and no `CubeTypeO2ResidualRDs`. The four
completeness inputs of `o2_main_decl_irrClass` are all discharged by the single Path A
classification `irrClass_of_genericAgree_direct_of_faceType`, which does not use the
`RegJet`/`LevelReg`/`TypeAlpha` case split.

## Open residual of `BranchBFaceTypeProp` (not proved here)

The hypothesis is not decomposed into named residual Props in this module, because no committed
assembly theorem reduces `BranchBFaceTypeProp` to a list of face/support classes. By the Astra
progress record (checkpoint 58, 2026-12-02; `docs/conjectures/o2-face-divisor-progress-astra-20261201.md`),
in terms of the `fFaces` rows `A = (D5, {0,1,2,4})`, `B = (D6, {0,1,2,4})`,
`C = (D6, {0,1,3,5})`:

* closed in Lean: the original active nonedge `A` face, and the nonedge non-`D2` `C` face;
* `B`: the nonedge base-constant branch is excluded; the moving rational base map case is open;
* `C`: the `D2`-divisible exceptional case is open;
* open: the distinguished edges (edge14 motion is checked, its descent and exclusion are not);
* open: the inactive, bottom and full-face/full-support assembly into `BranchBFaceTypeProp`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Finset MvPolynomial O2Thm5Statement O2MainConditional O2SepIrr

noncomputable section

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **O2 main classification from Path A, modulo the face-type input.** The conclusion is
verbatim the statement of `O2MainProof.o2_main_decl`. The only hypothesis is
`BranchBFaceTypeProp K`, which is open. -/
theorem o2_main_decl_of_faceType (hF : BranchBFaceTypeProp K) :
    (∀ P : MvPolynomial (Fin 8) K, PolyMA P →
      (GenericAgree (evalP P) ↔
        ∃ R, O2List (IrrList (K := K)) R ∧ U0DeclEquiv (evalP P) (evalP R))) ∧
    (∀ R, O2List (IrrList (K := K)) R → GenericAgree (evalP R)) ∧
    SeparationInputs (O2List (IrrList (K := K))) U0DeclEquiv O2SepAssembly.O2Rel :=
  o2_main_decl_irrClass
    (fun _ hMA hirr hvars hGA _ ↦
      irrClass_of_genericAgree_direct_of_faceType hF hirr hMA hvars hGA)
    (fun _ hMA hirr hvars hGA _ ↦
      irrClass_of_genericAgree_direct_of_faceType hF hirr hMA hvars hGA)
    (fun _ hMA hirr hvars hGA _ ↦
      irrClass_of_genericAgree_direct_of_faceType hF hirr hMA hvars hGA)
    (fun _ hMA hirr hvars hGA _ _ _ ↦
      irrClass_of_genericAgree_direct_of_faceType hF hirr hMA hvars hGA)

end

end IntegrableSystems.CubeType.O2DirectPhase3
