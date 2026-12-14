module

public import O2Statement
import IntegrableSystems.Classification.CubeTypeO2ChallengeProof

/-!
# Comparator solution for Problem O2

The comparator loads Challenge and Solution in separate environments. The
definitions imported through `O2Statement` are identical to those inlined into
the standalone, Mathlib-only `Challenge.lean`.

Proves `O2Challenge.o2_irrClass_unconditional` directly from the unconditional
classification theorem `IntegrableSystems.CubeType.O2ChallengeProof.o2_irrClass_unconditional`.
-/

@[expose] public section

namespace O2Challenge

open MvPolynomial

section Bridge

variable {K : Type*} [Field K]

private def ofLibInit {L : Type*} (v : IntegrableSystems.CubeType.Initial L) :
    O2Challenge.Initial L :=
  ⟨v.x, v.x₁, v.x₂, v.x₃, v.x₄, v.x₁₂, v.x₁₃, v.x₁₄, v.x₂₃, v.x₂₄, v.x₃₄⟩

private def ofLibHom (a : IntegrableSystems.CubeType.HomDeclRep K) :
    O2Challenge.HomDeclRep K :=
  match a with
  | .miwa r => .miwa r
  | .edge r => .edge r
  | .face l i => .face l i
  | .cubic k r => .cubic k r
  | .affine p q r => .affine p q r

private def ofLibIrr (a : IntegrableSystems.CubeType.O2SepIrr.IrrRep K) :
    O2Challenge.IrrRep K :=
  match a with
  | .hom h => .hom (ofLibHom h)
  | .ess p q r => .ess p q r
  | .excEdge => .excEdge
  | .binom i κ => .binom i κ
  | .sbkp γ => .sbkp γ

private theorem genericAgree_toLib {Q : (Fin 8 → K) → K}
    (h : O2Challenge.GenericAgree Q) : IntegrableSystems.CubeType.GenericAgree Q := by
  rcases h with ⟨g, hg, hall⟩
  exact ⟨g, hg, fun z hz ↦ hall z hz⟩

private theorem gen2_eq :
    (O2Challenge.Symmetry.gen 2 : Fin 8 → Fin 8) =
      (IntegrableSystems.CubeType.Symmetry.gen 2 : Fin 8 → Fin 8) := by
  funext i; fin_cases i <;> rfl

private theorem u0DeclStep_ofLib {Q Q' : (Fin 8 → K) → K}
    (h : IntegrableSystems.CubeType.U0DeclStep Q Q') : O2Challenge.U0DeclStep Q Q' := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, ?_⟩
  rcases h3 with hsc | hmob | hsym | htw
  · exact Or.inl hsc
  · rcases hmob with ⟨a, b, c, d, hdet, hG, v, hv⟩
    exact Or.inr (Or.inl ⟨a, b, c, d, hdet, hG, ofLibInit v, hv⟩)
  · exact Or.inr (Or.inr (Or.inl (by rw [gen2_eq]; exact hsym)))
  · exact Or.inr (Or.inr (Or.inr htw))

private theorem u0DeclEquiv_ofLib {Q Q' : (Fin 8 → K) → K}
    (h : IntegrableSystems.CubeType.U0DeclEquiv Q Q') : O2Challenge.U0DeclEquiv Q Q' := by
  induction h with
  | rel _ _ hr => exact Relation.EqvGen.rel _ _ (u0DeclStep_ofLib hr)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private theorem homValid_ofLib {a : IntegrableSystems.CubeType.HomDeclRep K}
    (h : a.Valid ∧ (a.kind = .miwa ∨ a.kind = .edge ∨ a.kind = .affine)) :
    (ofLibHom a).Valid ∧
      ((ofLibHom a).kind = .miwa ∨ (ofLibHom a).kind = .edge ∨ (ofLibHom a).kind = .affine) := by
  cases a with
  | miwa r => exact ⟨h.1, Or.inl rfl⟩
  | edge r => exact ⟨h.1, Or.inr (Or.inl rfl)⟩
  | face l i => exact False.elim (by rcases h.2 with h1 | h1 | h1 <;> cases h1)
  | cubic k r => exact False.elim (by rcases h.2 with h1 | h1 | h1 <;> cases h1)
  | affine p q r => exact ⟨h.1, Or.inr (Or.inr rfl)⟩

private theorem irrValid_ofLib {a : IntegrableSystems.CubeType.O2SepIrr.IrrRep K}
    (h : a.Valid) : (ofLibIrr a).Valid := by
  cases a with
  | hom ha => exact homValid_ofLib h
  | ess p q r => exact h
  | excEdge => trivial
  | binom i κ => exact h
  | sbkp γ => exact h

private theorem bkpTerms_eq :
    O2Challenge.Symmetry.bkpTerms = IntegrableSystems.CubeType.Symmetry.bkpTerms := rfl

private theorem q3Terms_eq :
    O2Challenge.ConfluentSBKP.q3Terms = IntegrableSystems.CubeType.ConfluentSBKP.q3Terms := rfl

private theorem q2Terms_eq :
    O2Challenge.ConfluentSBKP.q2Terms = IntegrableSystems.CubeType.ConfluentSBKP.q2Terms := rfl

private theorem coeffC_eq (c : K) :
    O2Challenge.ConfluentSBKP.coeffC c = IntegrableSystems.CubeType.ConfluentSBKP.coeffC c := by
  funext S
  simp only [O2Challenge.ConfluentSBKP.coeffC, IntegrableSystems.CubeType.ConfluentSBKP.coeffC,
    O2Challenge.Symmetry.ofList, IntegrableSystems.CubeType.Symmetry.ofList,
    bkpTerms_eq, q3Terms_eq, q2Terms_eq]

private theorem sBKPc_eq (c : K) :
    O2Challenge.ConfluentSBKP.sBKPc c = IntegrableSystems.CubeType.ConfluentSBKP.sBKPc c := by
  unfold O2Challenge.ConfluentSBKP.sBKPc IntegrableSystems.CubeType.ConfluentSBKP.sBKPc
    O2Challenge.polynomial IntegrableSystems.Multiaffine.polynomial
  rw [coeffC_eq]

private theorem cubePull_eq (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    O2Challenge.cubePull P μ = IntegrableSystems.CubeType.cubePull P μ := by
  rfl

private theorem ltMu_eq (γ : K × K × K × K) :
    O2Challenge.O2ListLevelTwist.ltMu γ = IntegrableSystems.CubeType.O2ListLevelTwist.ltMu γ := by
  rfl

private theorem sBKPγ_eq (γ : K × K × K × K) :
    O2Challenge.O2ListLevelTwist.sBKPγ γ = IntegrableSystems.CubeType.O2ListLevelTwist.sBKPγ γ := by
  unfold O2Challenge.O2ListLevelTwist.sBKPγ IntegrableSystems.CubeType.O2ListLevelTwist.sBKPγ
  rw [sBKPc_eq, ltMu_eq, cubePull_eq]

private theorem irrPoly_ofLib (a : IntegrableSystems.CubeType.O2SepIrr.IrrRep K) :
    O2Challenge.irrPoly (ofLibIrr a) = IntegrableSystems.CubeType.O2SepIrr.irrPoly a := by
  cases a with
  | hom ha => cases ha <;> rfl
  | ess p q r => rfl
  | excEdge => rfl
  | binom i κ => rfl
  | sbkp γ => exact sBKPγ_eq γ

end Bridge

theorem o2_irrClass_unconditional {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → IrrClass R := by
  intro R hMA hIrr hVars hGA
  obtain ⟨a, hV, hEq⟩ :=
    IntegrableSystems.CubeType.O2ChallengeProof.o2_irrClass_unconditional R hMA hIrr hVars
      (genericAgree_toLib hGA)
  refine ⟨ofLibIrr a, irrValid_ofLib hV, ?_⟩
  rw [irrPoly_ofLib]
  exact u0DeclEquiv_ofLib hEq

end O2Challenge
