module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Q2

/-!
# S1.7, Proposition 64.3: the reduction to its analytic core (O2F-82, lane L52)

Jet tower `docs/conjectures/o2-jet-tower.md` §64 (Proposition 64.3).

The named step `Prop64_3R` (`CubeTypeO2ConjS1S17LL`) has the hypotheses `4 ∈ Z_up` and
`ℓ_a = X₇ − ε₀X₀ − c₃X₃` at the generic point, and the conclusion "hypothesis of Lemma 56.3 or the
factor `γ(X₀, X₃)X₇ + δ(X₀, X₃)`". The first lines of the proof of Proposition 64.3 are algebra:

* Lemma 56.1 in `E₄` (`linRule_of_bRule_E4`, `linRule_inj`): `ε₂ = 0`, `ε₀ = e₀`, `ε₁ = c₃`
  (`low3_exitGrad`);
* `ε₂ ≡ 0` gives `e = e(a₀, a₁)` (`∂₂eN = ∂₂eD = 0`);
* `c₃ ≡ 0` (`∂₁e ≡ 0`) gives the hypothesis of Lemma 56.3 (`ε₁ = ε₂ = 0`, `K = 0`).

What remains is the analytic part of the proof of Proposition 64.3 (the function `W = γB − δA` and
the expansion of the upper tops at order `ε`), stated as the named Props

* `Prop64_3W`: `4 ∈ Z_up`, `e = e(a₀, a₁)` with `∂₁e ≢ 0`, `R_a = λ_a·(X₇ − ∂₀e·X₀ − ∂₁e·X₃)` ⇒
  `LinFactor R {0, 3}`;
* `Prop64_3Wm`: the mirror (`6 ∈ Z_up`, `X₁`, `LinFactor R {0, 1}`).

Proved here: **`prop64_3R_of`** (`Prop64_3W → Prop64_3R`), **`prop64_3Rm_of`**
(`Prop64_3Wm → Prop64_3Rm`), characteristic zero.

Not claimed: `Prop64_3W`, `Prop64_3Wm`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

variable {R : MvPolynomial (Fin 8) K}

/-! ## The named analytic cores -/

/-- **Proposition 64.3, analytic part** (`W = γ(X₀, X₃)B − δ(X₀, X₃)A` vanishes): in `E₄` with
`4 ∈ Z_up`, an exit `e = e(a₀, a₁)` with `∂₁e ≢ 0` and `R_a = λ_a·(X₇ − ∂₀e·X₀ − ∂₁e·X₃)` at the
generic point give the factor `γ(X₀, X₃)X₇ + δ(X₀, X₃)`. -/
def Prop64_3W : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E →
  E.E4 → E.ZUp 4 → pderiv 2 E.eN = 0 → pderiv 2 E.eD = 0 →
  pderiv 1 E.eN * E.eD - E.eN * pderiv 1 E.eD ≠ 0 →
  Generic3 (fun a ↦ lowJet R E a =
    lamLin (E.lamAt a) * (X 7 - C (E.exitGrad a 0) * X 0 - C (E.exitGrad a 1) * X 3)) →
  LinFactor R {0, 3}

/-- **Proposition 64.3, analytic part, the mirror** (`6 ∈ Z_up`, `X₁`). -/
def Prop64_3Wm : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E →
  E.E4 → E.ZUp 6 → pderiv 2 E.eN = 0 → pderiv 2 E.eD = 0 →
  pderiv 1 E.eN * E.eD - E.eN * pderiv 1 E.eD ≠ 0 →
  Generic3 (fun a ↦ lowJet R E a =
    lamLin (E.lamAt a) * (X 7 - C (E.exitGrad a 0) * X 0 - C (E.exitGrad a 1) * X 1)) →
  LinFactor R {0, 1}

/-! ## Algebra -/

/-- A linear rule determines its linear factor. -/
theorem linRule_inj {l : Fin 4 → K} (hl : l ≠ 0) {e0 e0' : K} {c c' : Fin 6 → K}
    (h : linRule l e0 c = linRule l e0' c') : e0 = e0' ∧ c = c' := by
  have h' : linL56 e0 c = linL56 e0' c' := mul_left_cancel₀ (lamLin_ne_zero hl) h
  have ev : ∀ k : Fin 8, eval (Pi.single k 1) (linL56 e0 c) =
      eval (Pi.single k 1) (linL56 e0' c') := fun k ↦ by rw [h']
  have e0 := ev 0; have e1 := ev 1; have e2 := ev 2; have e3 := ev 3
  have e4 := ev 4; have e5 := ev 5; have e6 := ev 6
  simp [linL56] at e0 e1 e2 e3 e4 e5 e6
  refine ⟨e0, funext fun k ↦ ?_⟩
  fin_cases k <;> assumption

/-- `λ·(X₇ − e₀X₀ − cX_v)` (`v ∈ {1, 3}`) as a linear rule. -/
theorem low3_eq_linRule (l : Fin 4 → K) (e0 c : K) :
    lamLin l * (X 7 - C e0 * X 0 - C c * X 3) = linRule l e0 ![0, 0, c, 0, 0, 0] := by
  simp [linRule, linL56]

theorem low1_eq_linRule (l : Fin 4 → K) (e0 c : K) :
    lamLin l * (X 7 - C e0 * X 0 - C c * X 1) = linRule l e0 ![c, 0, 0, 0, 0, 0] := by
  simp [linRule, linL56]

variable [CharZero K]

/-- **Lemma 56.1 for a level-one support `{v}`** in `E₄`: `ε₀ = e₀`, `ε₁ = c`, `ε₂ = 0`. -/
theorem low_exitGrad (hS : S16Setting R E) (hE4 : E.E4) {b : Fin 3 → K} (hb : eval b E.eD ≠ 0)
    (hl : E.lamAt b 2 ≠ 0 ∨ E.lamAt b 3 ≠ 0) {e0 : K} {c : Fin 6 → K} (hc3 : c 3 = 0)
    (hc4 : c 4 = 0) (hc5 : c 5 = 0) (h : lowJet R E b = linRule (E.lamAt b) e0 c) :
    E.exitGrad b 2 = 0 ∧ E.exitGrad b 0 = e0 ∧ E.exitGrad b 1 = c 0 + c 1 + c 2 := by
  obtain ⟨-, κ, hκ⟩ := hess_eq_bRule hS.ma hS.ord.1 E b hb
  have hκ' : lowJet R E b = bRule (E.lamAt b) (E.exitGrad b) κ := hκ
  obtain ⟨hl0, hl1⟩ := lamAt_E4 hE4 b
  obtain ⟨q46, q56, q14, q15, q24, q25, -, -⟩ := eval_ptq_linRule hl0 hl1 e0 hc3 hc4 hc5
  rw [← h, hκ'] at q46 q56 q14 q15 q24 q25
  obtain ⟨hε, c', hc'3, hc'4, hc'5, hs, hb'⟩ := linRule_of_bRule_E4 hl0 hl1 hl q46 q56
    (by rw [q14, q15]; ring) (by rw [q24, q25]; ring)
  have hl' : E.lamAt b ≠ 0 := by
    intro h0; rcases hl with h | h <;> exact h (by rw [h0]; rfl)
  obtain ⟨he, hc⟩ := linRule_inj hl' (h.symm.trans (hκ'.trans hb'))
  exact ⟨hε, he.symm, by rw [← hs, hc]⟩

/-- `∂ᵢe ≡ 0` at the generic point forces `∂ᵢeN = ∂ᵢeD = 0`. -/
theorem pderiv_zero_of_exitGrad {E : ExitData R} (hD : E.eD ≠ 0) {i : Fin 3}
    (h : Generic3 (fun a ↦ E.exitGrad a i = 0)) : pderiv i E.eN = 0 ∧ pderiv i E.eD = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨g, hg, hgen⟩ := h
  refine pderiv_eq_zero_of_wr E.cop (eq_zero_of_generic (mul_ne_zero hg hD) fun a ha ↦ ?_)
  rw [map_mul] at ha
  exact wr_eval_of_exitGrad E a (right_ne_zero_of_mul ha) i (hgen a (left_ne_zero_of_mul ha))

theorem exitGrad_eq_zero_of_pderiv {E : ExitData R} {i : Fin 3} (hN : pderiv i E.eN = 0)
    (hD : pderiv i E.eD = 0) (a : Fin 3 → K) : E.exitGrad a i = 0 := by
  simp [ExitData.exitGrad, hN, hD]

/-- The generic nonvanishing of the lower `λ` in `E₄`. -/
theorem generic_lamLo (hS : S16Setting R E) :
    Generic3 (fun a : Fin 3 → K ↦ eval a E.eD ≠ 0 ∧ (E.lamAt a 2 ≠ 0 ∨ E.lamAt a 3 ≠ 0)) := by
  rcases lam45_of_notSubC E hS.notC with h4 | h5
  · refine ⟨E.eD * E.lam 4, mul_ne_zero hS.eD h4, fun a ha ↦ ⟨left_ne_zero_of_mul (by
      rwa [map_mul] at ha), Or.inl (by rwa [lamAt_two, ← map_mul])⟩⟩
  · refine ⟨E.eD * E.lam 5, mul_ne_zero hS.eD h5, fun a ha ↦ ⟨left_ne_zero_of_mul (by
      rwa [map_mul] at ha), Or.inr (by rwa [lamAt_three, ← map_mul])⟩⟩

/-- The common reduction of Proposition 64.3 and its mirror. -/
private theorem q3_reduce (hS : S16Setting R E) (hE4 : E.E4) {v : Fin 8}
    (hv : ∀ (l : Fin 4 → K) (e0 c : K), ∃ cv : Fin 6 → K, cv 3 = 0 ∧ cv 4 = 0 ∧ cv 5 = 0 ∧
      cv 0 + cv 1 + cv 2 = c ∧ lamLin l * (X 7 - C e0 * X 0 - C c * X v) = linRule l e0 cv)
    (hL : Generic3 (fun a ↦ ∃ e0 c : K,
      lowJet R E a = lamLin (E.lamAt a) * (X 7 - C e0 * X 0 - C c * X v)))
    (hW : pderiv 2 E.eN = 0 → pderiv 2 E.eD = 0 →
      pderiv 1 E.eN * E.eD - E.eN * pderiv 1 E.eD ≠ 0 →
      Generic3 (fun a ↦ lowJet R E a =
        lamLin (E.lamAt a) * (X 7 - C (E.exitGrad a 0) * X 0 - C (E.exitGrad a 1) * X v)) →
      LinFactor R ({0, v} : Finset (Fin 8))) :
    L563Hyp R E ∨ LinFactor R ({0, v} : Finset (Fin 8)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  -- the exit gradient at the generic point
  have hgen : Generic3 (fun a ↦ eval a E.eD ≠ 0 ∧ E.exitGrad a 2 = 0 ∧
      lowJet R E a = lamLin (E.lamAt a) *
        (X 7 - C (E.exitGrad a 0) * X 0 - C (E.exitGrad a 1) * X v)) := by
    refine generic3_imp (fun a ⟨⟨e0, c, hj⟩, hb, hl⟩ ↦ ?_) (generic3_and hL (generic_lamLo hS))
    obtain ⟨cv, h3, h4, h5, hs, hcv⟩ := hv (E.lamAt a) e0 c
    obtain ⟨h2, h0, h1⟩ := low_exitGrad hS hE4 hb hl h3 h4 h5 (hj.trans hcv)
    refine ⟨hb, h2, ?_⟩
    rw [hj, h0, h1, hs]
  obtain ⟨n2, d2⟩ := pderiv_zero_of_exitGrad hS.eD (generic3_imp (fun a h ↦ h.2.1) hgen)
  by_cases hW1 : pderiv 1 E.eN * E.eD - E.eN * pderiv 1 E.eD = 0
  · -- `∂₁e ≡ 0`: Lemma 56.3
    obtain ⟨n1, d1⟩ := pderiv_eq_zero_of_wr E.cop hW1
    left
    refine generic3_imp (fun a ⟨_, h2, hj⟩ ↦ ?_) hgen
    have h1 := exitGrad_eq_zero_of_pderiv n1 d1 a
    refine ⟨h1, h2, ?_⟩
    rw [hj, h1, bRule_zero_eq_linRule _ h1 h2]
    simp [linRule, linL56]
  · exact Or.inr (hW n2 d2 hW1 (generic3_imp (fun a h ↦ h.2.2) hgen))

/-- **`Prop64_3R` from its analytic core.** -/
theorem prop64_3R_of (hW : Prop64_3W (K := K)) : Prop64_3R (K := K) := by
  intro R E hS hE4 hZ hL
  exact q3_reduce hS hE4 (v := 3)
    (fun l e0 c ↦ ⟨![0, 0, c, 0, 0, 0], rfl, rfl, rfl, by simp, low3_eq_linRule l e0 c⟩) hL
    (hW R E hS hE4 hZ)

/-- **`Prop64_3Rm` from its analytic core.** -/
theorem prop64_3Rm_of (hW : Prop64_3Wm (K := K)) : Prop64_3Rm (K := K) := by
  intro R E hS hE4 hZ hL
  exact q3_reduce hS hE4 (v := 1)
    (fun l e0 c ↦ ⟨![c, 0, 0, 0, 0, 0], rfl, rfl, rfl, by simp, low1_eq_linRule l e0 c⟩) hL
    (hW R E hS hE4 hZ)

end

end IntegrableSystems.CubeType.O2ConjS1
