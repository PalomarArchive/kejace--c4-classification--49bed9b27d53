module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17LU

/-!
# S1.7, case (L) (Theorem 64.5 (L)): named steps and the assembly (O2F-82, lane L34)

Jet tower `docs/conjectures/o2-jet-tower.md` §§56, 58, 64 (Lemma 56.1, Lemma 56.2, Lemma 56.5,
Theorem 58.3 (L), Lemma 64.1, Propositions 58.2, 64.3, 64.4, Theorem 64.5 (L)).

Case (L) of `S16Setting` with `E₄`: `R_a = λ_a·ℓ_a`, `ℓ_a = X₇ − ε₀X₀ − c_a·X` (Lemma 56.1). The
paper splits on the level-two part `c_s` of `c`:

* `c_s ≡ 0` (`LowLin1`): `c ≡ 0` is the hypothesis of Lemma 56.3; otherwise, if some upper cube
  is regular (Lemma 64.1), the nine equations of Lemma 56.2 and Lemma 56.5 give a constant exit
  and `c(a′) = 0`, i.e. case (U) as well, and Proposition 58.2 gives `K ≡ 0`, hence the
  hypothesis of Lemma 56.3; if no upper cube is regular (`s = 4`, support `{3}`, or its mirror
  `s = 6`, support `{1}`), Proposition 64.3 gives the factor `γ(X₀, X₃)X₇ + δ(X₀, X₃)` (mirror
  `γ(X₀, X₁)X₇ + δ(X₀, X₁)`).
* `c_s ≢ 0` (only on `B_s`): the nine equations and Lemma 56.5 give `e = φ(a₂)`,
  `ℓ_a = X₇ − φ′X_s − κ_a(X_p − X_q)`, and Proposition 64.4 gives `κ ≡ 0`: the hypotheses of
  Theorem 63.1.

* `LowLin1 R E` (`c_s ≡ 0`), `Low3 R E v` (`ℓ_a = X₇ − ε₀X₀ − c·X_v`).
* Named steps (statements only): `Thm64L1Reg` (Lemma 64.1, Lemma 56.2, Lemma 56.5, `Σc = ε₁`),
  `Prop64_3R` and its mirror `Prop64_3Rm`, `Prop64_4R` (Lemma 56.2, Lemma 56.5, Proposition 64.4).
* **`thm64L_of`** (characteristic zero): `Thm64L` from these and `Prop58_2R`
  (`CubeTypeO2ConjS1S17LU`), through `l563Hyp_of_kZero16`.
* **`s1_7_of_steps`**: `S1_7` from all named steps of S1.7.

Not claimed: the named steps.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

section Defs

variable {R : MvPolynomial (Fin 8) K}

/-- Case (L) with a level-one vector `c` (`c₄ = c₅ = c₆ = 0`) at the generic point. -/
def LowLin1 (R : MvPolynomial (Fin 8) K) (E : ExitData R) : Prop :=
  Generic3 (fun a ↦ ∃ (e0 : K) (c : Fin 8 → K), c 4 = 0 ∧ c 5 = 0 ∧ c 6 = 0 ∧
    lowJet R E a = lamLin (E.lamAt a) * (X 7 - C e0 * X 0 - ∑ v, C (c v) * X v))

/-- `ℓ_a = X₇ − ε₀X₀ − c·X_v` at the generic point (support `{v}`). -/
def Low3 (R : MvPolynomial (Fin 8) K) (E : ExitData R) (v : Fin 8) : Prop :=
  Generic3 (fun a ↦ ∃ e0 c : K, lowJet R E a = lamLin (E.lamAt a) * (X 7 - C e0 * X 0 - C c * X v))

end Defs

/-! ## Named steps -/

/-- **Theorem 64.5 (L) with `c_s ≡ 0`, the regular part** (Lemma 64.1 and its mirror, the nine
equations of Lemma 56.2 with `c′₄ = c′₅ = c′₆ = 0`, Lemma 56.5, `Σc = ε₁`; Theorem 58.3 (L) for the
class `(123, 123)`): the hypothesis of Lemma 56.3; or a constant exit with `c(a′) = 0` (case (U));
or the support `{3}` with `4 ∈ Z_up`, or its mirror, the support `{1}` with `6 ∈ Z_up`. -/
def Thm64L1Reg : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E →
  E.E4 → LowLin1 R E →
  L563Hyp R E ∨ (∃ y, E.ConstAt y ∧ UpTriv R E) ∨ (E.ZUp 4 ∧ Low3 R E 3) ∨ (E.ZUp 6 ∧ Low3 R E 1)

/-- **Proposition 64.3** (a level-one exit in `E₄`): `4 ∈ Z_up`, `ℓ_a = X₇ − ε₀X₀ − c₃X₃` give the
factor `γ(X₀, X₃)X₇ + δ(X₀, X₃)` (when `c₃ ≡ 0` the hypothesis of Lemma 56.3 holds instead). -/
def Prop64_3R : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E →
  E.E4 → E.ZUp 4 → Low3 R E 3 → L563Hyp R E ∨ LinFactor R {0, 3}

/-- **Proposition 64.3, the mirror**: `6 ∈ Z_up`, `ℓ_a = X₇ − ε₀X₀ − c₁X₁` give the factor
`γ(X₀, X₁)X₇ + δ(X₀, X₁)`. -/
def Prop64_3Rm : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E →
  E.E4 → E.ZUp 6 → Low3 R E 1 → L563Hyp R E ∨ LinFactor R {0, 1}

/-- **Theorem 64.5 (L) with `c_s ≢ 0`** (only on `B_s`; all upper cubes are regular; the nine
equations, Lemma 56.5 and Proposition 64.4): the hypotheses of Theorem 63.1 for a slot `s`. -/
def Prop64_4R : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E →
  E.E4 → LowLin R E → ¬ LowLin1 R E → ∃ s ∈ ({4, 5, 6} : Finset (Fin 8)), T631Hyp R E s

/-! ## The assembly -/

variable [CharZero K]

/-- **O2F-82, case (L).** `Thm64L` from the named steps. -/
theorem thm64L_of (h1 : Thm64L1Reg (K := K)) (h3 : Prop64_3R (K := K))
    (h3m : Prop64_3Rm (K := K)) (h4 : Prop64_4R (K := K)) (h582 : Prop58_2R (K := K)) :
    Thm64L (K := K) := by
  intro R E hS hE4 hL
  by_cases hL1 : LowLin1 R E
  · rcases h1 R E hS hE4 hL1 with h | ⟨y, hc, hU⟩ | ⟨hz, h⟩ | ⟨hz, h⟩
    · exact Or.inl h
    · exact Or.inl (l563Hyp_of_kZero16 hS hc (h582 R E y hS hE4 hc hU hL))
    · rcases h3 R E hS hE4 hz h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases h3m R E hS hE4 hz h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inl (h4 R E hS hE4 hL hL1))

/-- **S1.7 (Theorem 64.5) from all its named steps.** -/
theorem s1_7_of_steps (h55 : Thm55Excl (K := K)) (h452 : Prop45_2U (K := K))
    (h581 : Prop58_1 (K := K)) (h642 : Prop64_2 (K := K)) (hSh : Rem47_1Shape (K := K))
    (hRK : Rem47_1K (K := K)) (h582 : Prop58_2R (K := K)) (h451 : Lemma45_1R (K := K))
    (h1 : Thm64L1Reg (K := K)) (h3 : Prop64_3R (K := K)) (h3m : Prop64_3Rm (K := K))
    (h4 : Prop64_4R (K := K)) (h563 : Lemma56_3g (K := K)) (h631 : Thm63_1 (K := K)) :
    S1_7 (K := K) :=
  s1_7_of h55 (thm64U_of h452 h581 h642 hSh hRK h582 h451) (thm64L_of h1 h3 h3m h4 h582) h563 h631

end

end IntegrableSystems.CubeType.O2ConjS1
