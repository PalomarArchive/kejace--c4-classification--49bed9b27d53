/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.W2RootRigid
public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2CocycleStep
public import IntegrableSystems.Classification.O2DirectPhase3.NoE3Pull
public import IntegrableSystems.Classification.O2DirectPhase3.TwoSlotTypeCWrap

/-!
# O2 Direct-Proof Phase 3 — the final assembly (`Phase3Main`)

This module assembles every kernel-checked Phase 3 closure into the top-level case split of the
chart-free direct proof (`docs/conjectures/o2-completion-handoff.md` §2,
`docs/conjectures/o2-direct-phase3.md` §7):

1. **No-E3 normalization** (`exists_commonMob_no_e3`, `NoE3Pull`): after a generic common Möbius
   pullback `P'`, no irreducible factor of a split determinant `D_j(P')` (`j ≠ 7`) divides `∂₇P'`,
   and `O2TriRankLE2 P' ↔ O2TriRankLE2 P`.
2. **Escape E2** (`o2TriRankLE2_of_escapeE2_of_orbit2Sep`, `EscapeE2CocycleStep`): closed modulo the
   exact Prop `E2Orbit2Sep K` (lane P7).
3. **No escape** (`¬ EscapeE2 P'`, `NoE3Factor P'`): Theorem 1 (face lemma) and Branch B of the
   split-determinant programme should land in one of the closed cases collected in
   `Phase3ClosedCase` (`W₂`, face rank `≤ 2`, `(T0)`, three 2-slot Type-C Möbius surfaces, or
   `O2TriRankLE2` itself). That step is **open mathematics** (dossier §3, §7) and is isolated as
   the exact named Prop `O2NoEscapeCases K`.

Main results (all kernel-checked; the hypotheses are exactly the open Props):

* `phase3ClosedCase_o2TriRankLE2`: every closed case gives `O2TriRankLE2` (unconditional).
* `o2TriRankLE2_of_genericAgree_of_open (h2 : E2Orbit2Sep K) (hB : O2NoEscapeCases K)`.
* `irrClass_of_genericAgree_direct_of_open (h2 : E2Orbit2Sep K) (hB : O2NoEscapeCases K)`.

When lane P7 lands `e2Orbit2Sep : E2Orbit2Sep K`, the `h2` argument is filled by it in one line.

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

/-! ## §1. The no-E3 condition and the closed cases -/

/-- **No E3 factor**: no irreducible factor of a split determinant `D_j(P)` (`j ≠ 7`) divides
`A = ∂₇P`. This is the conclusion of the generic common Möbius pullback `exists_commonMob_no_e3`. -/
def NoE3Factor (P : MvPolynomial (Fin 8) K) : Prop :=
  ∀ j : Fin 8, j ≠ 7 → ∀ h : MvPolynomial (Fin 8) K, Irreducible h →
    h ∣ splitDet P j → ¬ h ∣ pderiv 7 P

/-- `P` vanishes on three 2-slot Type-C Möbius surfaces, one per face pair through slot 7
(the hypothesis of `parityRankLE2_of_three_mob_vanish`). -/
def ThreeMobTypeC (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ g23 φ g13 χ g12 ψ : K × K × K × K,
    gdet g23 ≠ 0 ∧ gdet φ ≠ 0 ∧ gdet g13 ≠ 0 ∧ gdet χ ≠ 0 ∧ gdet g12 ≠ 0 ∧ gdet ψ ≠ 0 ∧
    (∀ (x : Fin 8 → K) (a : K), mobDenVal g23 a ≠ 0 → mobDenVal φ a ≠ 0 →
      x 2 = a → x 3 = mobVal g23 a → x 7 = mobVal φ a → MvPolynomial.eval x P = 0) ∧
    (∀ (x : Fin 8 → K) (a : K), mobDenVal g13 a ≠ 0 → mobDenVal χ a ≠ 0 →
      x 1 = a → x 3 = mobVal g13 a → x 7 = mobVal χ a → MvPolynomial.eval x P = 0) ∧
    (∀ (x : Fin 8 → K) (a : K), mobDenVal g12 a ≠ 0 → mobDenVal ψ a ≠ 0 →
      x 1 = a → x 2 = mobVal g12 a → x 7 = mobVal ψ a → MvPolynomial.eval x P = 0)

/-- The **closed cases** of Phase 3: each one is known (kernel-checked) to give `O2TriRankLE2`
for an irreducible, full-support, multi-affine, generically agreeing rule
(`phase3ClosedCase_o2TriRankLE2`). Branch B is meant to land in one of them. -/
def Phase3ClosedCase (P : MvPolynomial (Fin 8) K) : Prop :=
  MemW2 P ∨ FaceRankLE2 P ∨ ZeroFirstOrderType P ∨ ThreeMobTypeC P ∨ O2TriRankLE2 P

/-- Every closed case gives `O2TriRankLE2` (unconditional):
`W₂` by `w2NonCaseJClosure` (root rigidity, Theorem A/B) and Case J; face rank by
`o2TriRankLE2_of_faceRankLE2`; `(T0)` by `irrClass_of_zeroFirstOrderType`; 2-slot Type C by
`parityRankLE2_of_three_mob_vanish`. -/
theorem phase3ClosedCase_o2TriRankLE2 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) (hC : Phase3ClosedCase P) :
    O2TriRankLE2 P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  rcases hC with hW | hF | hT0 | hC | hT
  · exact o2TriRankLE2_of_mem_W2 w2NonCaseJClosure hirr hMA hvars hGA hW
  · exact o2TriRankLE2_of_faceRankLE2 hirr hMA hvars hGA hF
  · exact o2TriRankLE2_of_irrClass hMA (irrClass_of_zeroFirstOrderType hirr hMA hvars hGA hT0)
  · obtain ⟨g23, φ, g13, χ, g12, ψ, h1, h2, h3, h4, h5, h6, e23, e13, e12⟩ := hC
    exact Or.inl
      (parityRankLE2_of_three_mob_vanish hMA g23 φ g13 χ g12 ψ h1 h2 h3 h4 h5 h6 e23 e13 e12)
  · exact hT

/-! ## §2. The exact open Prop of the no-escape branch -/

/-- **Exact open obligation (Theorem 1 + Branch B).** Every irreducible, full-support,
multi-affine, generically agreeing rule with no E2 escape and no E3 factor lies in a closed case.

Mathematical content (dossier §3, §7): the face lemma (Theorem 1 of
`o2-split-determinant-factorization.md`: without escapes every irreducible factor of `D₄, D₅, D₆`
is supported on one 2-face), followed by the classification of the face-supported factors
(1-slot, 2-slot Type C/Π/F, the nine cells of Theorem 9, Type F) into `W₂`, 2-slot Type C,
face rank `≤ 2` or `(T0)`. It is true (it follows from the jet-tower O2 theorem with
`o2TriRankLE2_of_irrClass`), but has no chart-free proof. -/
def O2NoEscapeCases (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ¬ EscapeE2 P → NoE3Factor P → Phase3ClosedCase P

/-! ## §3. Assembly -/

/-- **Phase 3 main theorem, modulo the two exact open Props.** -/
theorem o2TriRankLE2_of_genericAgree_of_open [IsAlgClosed K] [CharZero K]
    (h2 : E2Orbit2Sep K) (hB : O2NoEscapeCases K)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) : O2TriRankLE2 P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨t, _hg, hirr', hMA', hvars', hGA', hiff, hE3⟩ := exists_commonMob_no_e3 hirr hMA hvars hGA
  refine hiff.mp ?_
  by_cases hE2 : EscapeE2 (cubePull P fun _ ↦ ((t, 1, 1, 0) : K × K × K × K))
  · exact o2TriRankLE2_of_escapeE2_of_orbit2Sep h2 hirr' hMA' hvars' hGA' hE2
  · exact phase3ClosedCase_o2TriRankLE2 hirr' hMA' hvars' hGA'
      (hB _ hirr' hMA' hvars' hGA' hE2 hE3)

/-- **`IrrClass` from generic agreement, chart-free, modulo the two exact open Props.** -/
theorem irrClass_of_genericAgree_direct_of_open [IsAlgClosed K] [CharZero K]
    (h2 : E2Orbit2Sep K) (hB : O2NoEscapeCases K)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) : IrrClass P :=
  irrClass_of_o2TriRankLE2 hirr hMA hvars hGA
    (o2TriRankLE2_of_genericAgree_of_open h2 hB hirr hMA hvars hGA)

end

end IntegrableSystems.CubeType.O2DirectPhase3
