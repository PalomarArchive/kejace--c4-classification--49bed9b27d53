module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Statement
public import IntegrableSystems.Classification.CubeTypeO2SepLevelTwist
public import IntegrableSystems.Classification.CubeTypeO2ListLevelTwist
public import IntegrableSystems.Classification.CubeTypeO2LevelIdeal

/-!
# The conjS case of the O2 `thm5` input: scalar multiples of `sBKP^γ`, and Case J

Tickets O2F-13, O2F-14 and O2F-15 of `docs/formalization/o2-tickets.json`.

* `InW2`, `ConjS1`, `ConjS2`, `conjS_of` (O2F-13): Conjecture S splits by the order along the
  level subspace (Theorem 13 of the jet tower): **S1** (order exactly one: no such rule) and
  **S2** (order two, `R ∈ levelIdeal ^ 2`: the rule is in `IrrClass`); `conjS_of` is the case
  split. `ConjS1`, `ConjS2` are named open propositions.

* `irrClass_C_mul_sBKPγ`: every nonzero scalar multiple of `sBKP^γ` (with `gdet γ ≠ 0`) is in
  `IrrClass` (witness `IrrRep.sbkp γ`; the scalar is a declared equivalence). This checks the
  sentence of jet tower §37.1 that was not compiled.
* `caseJ_iff`: the linear system of Case J (Lemma 17.2) is equivalent to the form
  `F a b = C (jT a b) * f` with the matrix `jT = ![![-1, 1], ![1, 0]]`.

Not claimed: `ConjS1`, `ConjS2` (open), the conjS statement itself, O2.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2Thm5Statement IntegrableSystems.CubeType.O2SepIrr
open IntegrableSystems.CubeType.O2MainConditional IntegrableSystems.CubeType.O2LevelIdeal

noncomputable section

variable {K : Type*} [Field K]

/-! ## Scalar multiples of `sBKP^γ` (§37.1) -/

/-- **Scalar multiples of `sBKP^γ` are in `IrrClass`**: the witness is `IrrRep.sbkp γ`, valid
since `gdet γ ≠ 0`; the scalar `c ≠ 0` is a declared equivalence. -/
theorem irrClass_C_mul_sBKPγ [Infinite K] {c : K} (hc : c ≠ 0) {γ : K × K × K × K}
    (hγ : gdet γ ≠ 0) :
    IrrClass (C c * O2ListLevelTwist.sBKPγ γ) :=
  ⟨IrrRep.sbkp γ, hγ,
    Relation.EqvGen.symm _ _
      (O2SepLevelTwist.u0DeclEquiv_C_mul (O2ListLevelTwist.polyMA_sBKPγ γ) hc)⟩

/-! ## Case J (Lemma 17.2) -/

/-- The matrix of Case J: `jT a b`. -/
def jT : Fin 2 → Fin 2 → K := ![![-1, 1], ![1, 0]]

/-- **Case J versus Case Σ** (Lemma 17.2): the linear conditions on the four coefficients
`F a b` are equivalent to a single scalar `f` with `F a b = jT a b · f`. -/
theorem caseJ_iff (F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) :
    (F 0 0 + F 1 0 = 0 ∧ F 1 1 = 0 ∧ F 0 0 + F 0 1 = 0) ↔
      ∃ f, ∀ a b, F a b = C (jT a b) * f := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨-F 0 0, fun a b => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [jT] <;>
      first | ring1 | linear_combination h1 | linear_combination h2 | linear_combination h3
  · rintro ⟨f, hf⟩
    have h00 : F 0 0 = -f := by rw [hf 0 0]; simp [jT]
    have h01 : F 0 1 = f := by rw [hf 0 1]; simp [jT]
    have h10 : F 1 0 = f := by rw [hf 1 0]; simp [jT]
    have h11 : F 1 1 = 0 := by rw [hf 1 1]; simp [jT]
    exact ⟨by linear_combination h00 + h10, h11, by linear_combination h00 + h01⟩

/-! ## Conjecture S from S1 and S2 (O2F-13) -/

/-- **Order at least two along `Λ̃`**: membership in `levelIdeal ^ 2` (the space `W₂` of
Theorem 13). -/
def InW2 (R : MvPolynomial (Fin 8) K) : Prop := R ∈ levelIdeal (K := K) ^ 2

/-- **S1** [open]: no irreducible full-support GA rule of type (α) has order exactly one along
`Λ̃`. -/
def ConjS1 : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
    GenericAgree (evalP R) → TypeAlpha R → ¬ InW2 R → False

/-- **S2** [open]: an irreducible full-support GA rule of order two along `Λ̃` is in `IrrClass`. -/
def ConjS2 : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
    GenericAgree (evalP R) → InW2 R → IrrClass R

/-- **`conjS_of`**: the `conjS` input from S1 and S2 (case split on `InW2 R`). -/
theorem conjS_of (h1 : ConjS1 (K := K)) (h2 : ConjS2 (K := K)) :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → IrrClass R := by
  intro R hPM hIrr hvars hGA hTA
  by_cases hW : InW2 R
  · exact h2 R hPM hIrr hvars hGA hW
  · exact (h1 R hPM hIrr hvars hGA hTA hW).elim

end

end IntegrableSystems.CubeType.O2ConjS
