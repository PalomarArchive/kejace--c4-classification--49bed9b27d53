module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16Pair
public import IntegrableSystems.Classification.CubeTypeO2ConjS1

/-!
# S1.6 (Theorem 63.4): named steps and the assembly (O2F-81)

Jet tower `docs/conjectures/o2-jet-tower.md` §§57, 63 (Theorem 57.1, Theorem 63.1, Propositions 63.2,
63.3, Theorem 63.4).

* `S16Setting R E`: the common setting of S1.6 and S1.7 (GA, order one, not (C), `eD ≠ 0`,
  `Z_up ≠ {1, …, 6}`).
* `LinFactor R S`: `γ·X₇ + δ ∣ R` with `γ ≠ 0` and `γ, δ` in the variables `S` (`7 ∉ S`);
  **`false_of_linFactor`**: such a factor contradicts "irreducible of full support" when some
  `X_v`, `v ≠ 7`, is missing from `S`.
* `FactorS16 R`: the factor list of Theorem 63.4 (`X₇ − y*`; `γ(X_s)X₇ + δ(X_s)`, `s ∈ {0,1,3,4,5,6}`;
  `γ(X₀,X₃,X₄)X₇ + δ(…)`; its mirror in `X₀, X₁, X₆`).
* Named steps (statements only):
  - `Thm57U`: case (U) gives `X₇ − y*` (Proposition 45.2 (2), Corollary 47.4, Lemma 45.1);
  - `Thm57LReg`: case (L) off the four singular sub-branches reduces to the hypotheses of Lemma 56.3
    (`L563Hyp`) or of Theorem 63.1 (`T631Hyp s`) (Theorem 57.1 (L) with Lemmas 56.1, 56.2, 56.5;
    the support `c_v ≢ 0` is contradictory);
  - `Prop63_2R`, `Prop63_3R`: case (L) in the classes of (σ1), (σ3) resp. (σ4), (σ6) (the regular
    sub-branch by the proof of Theorem 57.1, the singular one by Propositions 63.2, 63.3);
  - `Lemma56_3g`: `Lemma56_3` with `γ ≠ 0` (the proof of `lemma56_3` constructs `γ = eD(X₀) ≠ 0`; the
    statement there only records `γ ≠ 0 ∨ δ ≠ 0`, which allows a unit `δ`).
* **`s1_6_of`** (characteristic zero): `Thm55Excl`, `Thm57U`, `Thm57LReg`, `Prop63_2R`, `Prop63_3R`,
  `Lemma56_3g`, `Thm63_1` give `S1_6`. The first pair dichotomy (U)/(L) is the proved
  `firstPair_UL` (Theorem 55.1 and the excluded classes `Thm55Excl`).

Not claimed: the named steps.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-! ## Factors that contradict irreducibility -/

/-- `γ·X₇ + δ` divides `R`, `γ ≠ 0`, `γ` and `δ` in the variables `S`. -/
def LinFactor (R : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) : Prop :=
  ∃ γ δ : MvPolynomial (Fin 8) K, (∀ v, v ∉ S → v ∉ γ.vars ∧ v ∉ δ.vars) ∧ γ ≠ 0 ∧
    (γ * X 7 + δ) ∣ R

/-- **A linear factor in `X₇` with a missing variable contradicts "irreducible of full support".** -/
theorem false_of_linFactor {R : MvPolynomial (Fin 8) K} {S : Finset (Fin 8)} (h7 : (7 : Fin 8) ∉ S)
    {w : Fin 8} (hw7 : w ≠ 7) (hwS : w ∉ S) (h : LinFactor R S) (hirr : Irreducible R)
    (hfull : R.vars = Finset.univ) : False := by
  classical
  obtain ⟨γ, δ, hvars, hγ, hdvd⟩ := h
  refine false_of_dvd_missing hdvd ?_ ⟨w, ?_⟩ hirr hfull
  · intro hu
    obtain ⟨c, -, hc⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
    have := congrArg (pderiv 7) hc
    rw [pderiv_C, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (hvars 7 h7).1, pderiv_eq_zero_of_notMem_vars (hvars 7 h7).2]
      at this
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at this
    exact hγ this
  · intro hw
    have h1 := vars_add_subset (γ * X 7) δ hw
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have h2 := vars_mul γ (X 7) h1
      rcases Finset.mem_union.mp h2 with h2 | h2
      · exact (hvars w hwS).1 h2
      · rw [vars_X] at h2
        exact hw7 (Finset.mem_singleton.mp h2)
    · exact (hvars w hwS).2 h1

/-- `X₇ − y` is a linear factor with `S = ∅`. -/
theorem linFactor_of_X7 {R : MvPolynomial (Fin 8) K} {y : K} (h : (X 7 - C y) ∣ R) :
    LinFactor R ∅ :=
  ⟨1, -C y, fun v _ ↦ by simp [vars_C], one_ne_zero, by simpa [sub_eq_add_neg] using h⟩

/-- The factors of Theorem 63.4. -/
def FactorS16 (R : MvPolynomial (Fin 8) K) : Prop :=
  LinFactor R ∅ ∨ (∃ s ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 8)), LinFactor R {s}) ∨
    LinFactor R {0, 3, 4} ∨ LinFactor R {0, 1, 6}

theorem false_of_factorS16 {R : MvPolynomial (Fin 8) K} (h : FactorS16 R) (hirr : Irreducible R)
    (hfull : R.vars = Finset.univ) : False := by
  rcases h with h | ⟨s, hs, h⟩ | h | h
  · exact false_of_linFactor (by decide) (w := 0) (by decide) (by decide) h hirr hfull
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact false_of_linFactor (by decide) (w := 2) (by decide) (by decide) h hirr hfull
  · exact false_of_linFactor (by decide) (w := 2) (by decide) (by decide) h hirr hfull
  · exact false_of_linFactor (by decide) (w := 2) (by decide) (by decide) h hirr hfull

/-! ## The setting and the named steps -/

variable {R : MvPolynomial (Fin 8) K}

/-- The common setting of S1.6 and S1.7. -/
structure S16Setting (R : MvPolynomial (Fin 8) K) (E : ExitData R) : Prop where
  ma : PolyMA R
  irr : Irreducible R
  full : R.vars = Finset.univ
  ga : GenericAgree (evalP R)
  ord : OrderOne R
  notC : ¬ SubC R
  eD : E.eD ≠ 0
  zup : ¬ ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v

/-- `E₄`: `P` vanishes on `Π₂` (`{1, 2, 3} ⊆ Z_lo`). -/
def ExitData.E4 (E : ExitData R) : Prop := ∀ v ∈ ({1, 2, 3} : Finset (Fin 8)), E.ZLo v

/-- The lower zero pattern is exactly `S` (on the indices `1, …, 6`). -/
def ExitData.ZLoEq (E : ExitData R) (S : Finset (Fin 8)) : Prop :=
  ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZLo v ↔ v ∈ S

/-- The upper zero pattern is exactly `S` (on the indices `1, …, 6`). -/
def ExitData.ZUpEq (E : ExitData R) (S : Finset (Fin 8)) : Prop :=
  ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v ↔ v ∈ S

/-- The classes of (σ1), (σ3): `(1, 1236)`, `(16, 1236)`, `(3, 1234)`, `(34, 1234)`. -/
def ExitData.Sigma13 (E : ExitData R) : Prop :=
  (E.ZUpEq {1, 2, 3, 6} ∧ (E.ZLoEq {1} ∨ E.ZLoEq {1, 6})) ∨
    (E.ZUpEq {1, 2, 3, 4} ∧ (E.ZLoEq {3} ∨ E.ZLoEq {3, 4}))

/-- The classes of (σ4), (σ6): `(4, 34)`, `(34, 34)`, `(6, 16)`, `(16, 16)`. -/
def ExitData.Sigma46 (E : ExitData R) : Prop :=
  (E.ZUpEq {3, 4} ∧ (E.ZLoEq {4} ∨ E.ZLoEq {3, 4})) ∨
    (E.ZUpEq {1, 6} ∧ (E.ZLoEq {6} ∨ E.ZLoEq {1, 6}))

/-- The hypothesis of Lemma 56.3 (lower rule trivial: `ε₁ = ε₂ = 0`, `K = 0`). -/
def L563Hyp (R : MvPolynomial (Fin 8) K) (E : ExitData R) : Prop :=
  Generic3 (fun a : Fin 3 → K ↦ E.exitGrad a 1 = 0 ∧ E.exitGrad a 2 = 0 ∧
    lowJet R E a = bRule (E.lamAt a) (E.exitGrad a) 0)

/-- The hypotheses of Theorem 63.1 for the slot `s` (exit `φ(a₂)`, `φ` not constant,
`R_a = λ_a·(X₇ − φ′(a₂)X_s)`). -/
def T631Hyp (R : MvPolynomial (Fin 8) K) (E : ExitData R) (s : Fin 8) : Prop :=
  pderiv 0 E.eN = 0 ∧ pderiv 0 E.eD = 0 ∧ pderiv 1 E.eN = 0 ∧ pderiv 1 E.eD = 0 ∧
    pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD ≠ 0 ∧
    Generic3 (fun a : Fin 3 → K ↦
      lowJet R E a = (X 7 - C (E.exitGrad a 2) * X s) * lamLin (E.lamAt a))

/-- **Theorem 57.1, case (U)** (Proposition 45.2 (2): `e ≡ y*`, `K = (a₂ − y*)K̃`; Corollary 47.4 on
the second pair: `C₀ ≡ 0` or `K = 0`; Lemma 45.1): `X₇ − y*` divides `R`. -/
def Thm57U : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E → ¬ E.E4 →
  UpTriv R E → LinFactor R ∅

/-- **Theorem 57.1, case (L), off the singular sub-branches** (Lemma 56.1: `ℓ_a = X₇ − ε₀X₀ − c_vX_v −
c_sX_s`; `c ≡ 0` is Lemma 56.3; `c_v ≢ 0` contradicts Lemmas 56.2, 56.5; `c_v ≡ 0`, `c_s ≢ 0` gives
`e = φ(a₂)`, `ε₀ = 0`, `c_s = φ′`, the hypotheses of Theorem 63.1). -/
def Thm57LReg : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E → ¬ E.E4 →
  ¬ E.Sigma13 → ¬ E.Sigma46 → LowLin R E →
  L563Hyp R E ∨ ∃ s ∈ ({4, 5, 6} : Finset (Fin 8)), T631Hyp R E s

/-- **The classes of (σ1), (σ3)**, case (L): Theorem 57.1 on the regular sub-branch, Proposition 63.2
on the singular one (factor `γ(X₁)X₇ + δ(X₁)`, resp. `X₃`). -/
def Prop63_2R : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E →
  E.Sigma13 → LowLin R E → FactorS16 R

/-- **The classes of (σ4), (σ6)**, case (L): Theorem 57.1 on the regular sub-branch, Proposition 63.3
(corrected form) on the singular one (factor `γ(X₀,X₃,X₄)X₇ + δ(…)`, or `γ(X₄)X₇ + δ(X₄)`; mirror). -/
def Prop63_3R : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E →
  E.Sigma46 → LowLin R E → FactorS16 R

/-- **Lemma 56.3 with `γ ≠ 0`** (the proof of `lemma56_3` takes `γ = eD(X₀)`). -/
def Lemma56_3g : Prop := ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R →
  R.vars = Finset.univ → GenericAgree (evalP R) → OrderOne R →
  ∀ E : ExitData R, E.eD ≠ 0 →
  Generic3 (fun a : Fin 3 → K ↦ E.exitGrad a 1 = 0 ∧ E.exitGrad a 2 = 0 ∧
    homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R) =
      bRule (fun i ↦ E.lamPt a (![1, 2, 4, 5] i)) (E.exitGrad a) 0) →
  ∃ γ δ : MvPolynomial (Fin 8) K, (∀ v, v ≠ 0 → v ∉ γ.vars ∧ v ∉ δ.vars) ∧ γ ≠ 0 ∧
    (γ * X 7 + δ) ∣ R

/-! ## From the hypotheses of Lemma 56.3 and Theorem 63.1 to a factor -/

theorem linFactor_of_single {R : MvPolynomial (Fin 8) K} {s : Fin 8}
    (h : ∃ γ δ : MvPolynomial (Fin 8) K, (∀ v, v ≠ s → v ∉ γ.vars ∧ v ∉ δ.vars) ∧ γ ≠ 0 ∧
      (γ * X 7 + δ) ∣ R) : LinFactor R {s} := by
  obtain ⟨γ, δ, hv, hγ, hd⟩ := h
  exact ⟨γ, δ, fun v hvs ↦ hv v (by simpa using hvs), hγ, hd⟩

theorem linFactor_of_l563 (h563 : Lemma56_3g (K := K)) {E : ExitData R} (hS : S16Setting R E)
    (h : L563Hyp R E) : LinFactor R {0} :=
  linFactor_of_single (h563 R hS.ma hS.irr hS.full hS.ga hS.ord E hS.eD h)

theorem linFactor_of_t631 (h631 : Thm63_1 (K := K)) {E : ExitData R} (hS : S16Setting R E)
    {s : Fin 8} (hs : s ∈ ({4, 5, 6} : Finset (Fin 8))) (h : T631Hyp R E s) : LinFactor R {s} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact linFactor_of_single
    (h631 R hS.ma hS.irr hS.full hS.ga hS.ord hS.notC E hS.eD s hs h1 h2 h3 h4 h5 hS.zup h6)

/-! ## Theorem 63.4 -/

/-- **O2F-81 (assembly).** `S1_6` from the named steps; the first pair dichotomy is `firstPair_UL`. -/
theorem s1_6_of [CharZero K] (h55 : Thm55Excl (K := K)) (hU : Thm57U (K := K))
    (hL : Thm57LReg (K := K)) (h632 : Prop63_2R (K := K)) (h633 : Prop63_3R (K := K))
    (h563 : Lemma56_3g (K := K)) (h631 : Thm63_1 (K := K)) : S1_6 (K := K) := by
  intro R hR hI hv hG h1 hC E hD hZU hZL
  have hS : S16Setting R E := ⟨hR, hI, hv, hG, h1, hC, hD, hZU⟩
  have hE4 : ¬ E.E4 := hZL
  suffices hF : FactorS16 R from false_of_factorS16 hF hI hv
  rcases firstPair_UL h55 hR hG h1.1 hC E hD hZU with hUp | hLow
  · exact Or.inl (hU R E hS hE4 hUp)
  · by_cases h13 : E.Sigma13
    · exact h632 R E hS h13 hLow
    by_cases h46 : E.Sigma46
    · exact h633 R E hS h46 hLow
    rcases hL R E hS hE4 h13 h46 hLow with h | ⟨s, hs, h⟩
    · exact Or.inr (Or.inl ⟨0, by decide, linFactor_of_l563 h563 hS h⟩)
    · exact Or.inr (Or.inl ⟨s, by simp at hs ⊢; tauto, linFactor_of_t631 h631 hS hs h⟩)

end

end IntegrableSystems.CubeType.O2ConjS1
