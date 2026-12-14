/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.NoE3Face

/-!
# O2 Direct-Proof Phase 3 — `FaceLemma`: the exact form of the face lemma

Theorem 1 of `docs/conjectures/o2-split-determinant-factorization.md` (the face lemma), in the exact
form in which its proof uses the escapes (dossier `o2-direct-phase3.md` §8, round
`docs/research/rounds/o2-face-lemma-exact-20261129`):

> Let `P` be irreducible, multi-affine, of full support and generically agreeing. If neither
> `D₁/D₄` nor `D₂/D₄` lies in `K(X₀, X₁, X₂, X₄)` (`¬ EscapeE2_12_14`, `¬ EscapeE2_12_24`) and E3 fails
> at the face `Φ₄` (`¬ E3Face4`), then every irreducible factor of `D_j`, `j ∈ {4, 5, 6}`, has its
> variables inside one of four slot sets (the traces of the 2-faces of the cube).

All three `j` use the two-path identities with lower cube `123` and the slot `4` of the upper cubes
`up-3, up-2, up-1`, so only the escapes at the face `Φ₄` enter. The paper proof uses discrete
valuations of `K(z)` along `{h = 0}` and dominance of restricted maps; the library has no such
infrastructure yet, so the lemma is recorded here as the exact named Prop `FaceLemmaProp K`.
Its hypotheses are implied by `¬ EscapeE2 P` and `NoE3All P` (`faceLemma_hyps_of`), which the
normalisation `exists_commonMob_noE3All` (`NoE3Face`) provides.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- The four admissible slot sets for a factor of `D_j` (`j = 4, 5, 6`): the common set `C_j`, the
private set `Π_j`, and the two faces `F′_j, F″_j` through `0` containing the private direction. -/
def faceSets : Fin 8 → Finset (Finset (Fin 8))
  | 4 => {{0, 1, 2}, {3, 5, 6}, {0, 1, 3, 5}, {0, 2, 3, 6}}
  | 5 => {{0, 1, 3}, {2, 4, 6}, {0, 1, 2, 4}, {0, 2, 3, 6}}
  | 6 => {{0, 2, 3}, {1, 4, 5}, {0, 1, 2, 4}, {0, 1, 3, 5}}
  | _ => ∅

/-- **Face-supported split determinants**: every irreducible factor of `D₄, D₅, D₆` has its
variables inside one admissible slot set. -/
def FaceSupportedSplitDets (P : MvPolynomial (Fin 8) K) : Prop :=
  ∀ j ∈ ({4, 5, 6} : Finset (Fin 8)), ∀ h : MvPolynomial (Fin 8) K, Irreducible h →
    h ∣ splitDet P j → ∃ S ∈ faceSets j, h.vars ⊆ S

/-- **Exact open obligation: the face lemma** (Theorem 1 of the factorization note, exact form).
Paper proof: the note §4, redone with these hypotheses in draft 0 of the round
`o2-face-lemma-exact-20261129`. Not a theorem of the library. -/
def FaceLemmaProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ¬ EscapeE2_12_14 P → ¬ EscapeE2_12_24 P → ¬ E3Face4 P →
    FaceSupportedSplitDets P

/-- The hypotheses of the face lemma follow from `¬ EscapeE2` and `NoE3All`. -/
theorem faceLemma_hyps_of {P : MvPolynomial (Fin 8) K} (hE2 : ¬ EscapeE2 P) (hE3 : NoE3All P) :
    ¬ EscapeE2_12_14 P ∧ ¬ EscapeE2_12_24 P ∧ ¬ E3Face4 P :=
  ⟨fun h ↦ hE2 (Or.inr (Or.inr (Or.inl h))), fun h ↦ hE2 (Or.inl h), not_e3Face4_of_noE3All hE3⟩

/-- Under the face lemma, a rule with no escapes has face-supported split determinants. -/
theorem faceSupported_of_faceLemma (hF : FaceLemmaProp K) {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hE2 : ¬ EscapeE2 P) (hE3 : NoE3All P) :
    FaceSupportedSplitDets P :=
  let h := faceLemma_hyps_of hE2 hE3
  hF P hirr hMA hvars hGA h.1 h.2.1 h.2.2

end

end IntegrableSystems.CubeType.O2DirectPhase3
