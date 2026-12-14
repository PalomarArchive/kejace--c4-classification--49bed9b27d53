module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Zup
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Basic
public import IntegrableSystems.Classification.CubeTypeO2ConjS1

/-!
# S1.8 (Corollary 87.6): the named Props and the assembly (O2F-86)

Statement-only skeleton of `docs/formalization/o2-conjS-S18-tickets.md` §§3–5 (second planning
pass of O2F-86). Jet tower `docs/conjectures/o2-jet-tower.md` §§59, 65, 86, 87; review
`docs/conjectures/o2-jet-tower-review-86-87.md`.

* Pair-level Props (numbers `λ, μ, κ, …`, all four tops agree, cleared): `FirstPairConst`,
  `FirstPairMob`, `SecondPairConst`, `SecondPairMob` (Props 65.3, 65.4, 65.6, 65.8, 65.10, 86.2,
  86.3, 86.4, 86.7, 86.13).
* Rule-level Props (`R` with the setting `S18Setting`): `FirstPairR`, `Prop86_5c`, `SecondPairConstR`,
  `Rem47_1c`, `KZeroDvd`, `Prop65_9`, `SecondPairMobR`, `Prop86_8R`, `Prop86_9`, `Prop87_2`,
  `Prop87_4`, `WFormV`, `Prop86_11`, `Prop87_3`, `SigmaS18`, and the theorem-level Props
  `ConstDvd` (Theorem 86.14), `ExitConst` (Theorems 65.11, 86.10, 87.5).
* **`generic3_or`** (O2F-86z, proved here): a dichotomy at the generic point between two conditions that
  are closed on a dense open set gives one of them at the generic point.
* **`s1_8_of`** (proved here): `Lemma65_1a`, `ExitConst` and `ConstDvd` give `S1_8`.

Not claimed: any of the named Props (only `generic3_or` and `s1_8_of` are theorems).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-! ## Patterns -/

/-- The level-two zero patterns of `λ` and `μ` agree, and neither level-two block is zero
(Remark 65.2, Proposition 65.8). -/
def Pat2 (l μ : Fin 4 → K) : Prop :=
  (l 2 = 0 ↔ μ 2 = 0) ∧ (l 3 = 0 ↔ μ 3 = 0) ∧ (l 2 + l 3 = 0 ↔ μ 2 + μ 3 = 0) ∧
    (l 2 ≠ 0 ∨ l 3 ≠ 0) ∧ (μ 2 ≠ 0 ∨ μ 3 ≠ 0)

/-- The level-one zero patterns of `λ` and `μ` agree (Möbius exit, Proposition 65.8). -/
def Pat1 (l μ : Fin 4 → K) : Prop :=
  (l 0 = 0 ↔ μ 0 = 0) ∧ (l 1 = 0 ↔ μ 1 = 0) ∧ (l 0 + l 1 = 0 ↔ μ 0 + μ 1 = 0)

/-- Constant exit: if `λ` has no level-one part, neither has `μ` (`g′ ≡ 0`, Remark 65.2). -/
def Pat1c (l μ : Fin 4 → K) : Prop := l 0 = 0 ∧ l 1 = 0 → μ 0 = 0 ∧ μ 1 = 0

/-! ## Pair-level Props (O2F-86a … O2F-86d) -/

/-- **O2F-86a. First pair, constant exit** (Props 65.3, 65.6 (a), 65.6 (b) first pair, 86.3):
`K′ = 0` or case (L). -/
def FirstPairConst : Prop := ∀ (l μ : Fin 4 → K) (κ κ' J : Fin 2 → Fin 2 → K), Pat1c l μ → Pat2 l μ →
  PolarCons (bRule l ![0, 0, 0] κ) (bil κ') (X 7 * aForm μ 0 J) → κ' = 0 ∨ TypeL l ![0, 0, 0] κ

/-- **O2F-86b. First pair, Möbius exit** (Props 65.8, 86.3). -/
def FirstPairMob : Prop := ∀ (p : K) (l μ : Fin 4 → K) (κ κ' J : Fin 2 → Fin 2 → K), p ≠ 0 →
  Pat1 l μ → Pat2 l μ → PolarCons (bRule l ![0, p, 0] κ) (bil κ') (X 7 * aForm μ p J) →
    κ' = 0 ∨ TypeL l ![0, p, 0] κ

/-- **O2F-86c. Second pair, constant exit, `K′ = 0`** (Props 65.4, 65.6, 86.2, 86.13; 86.4 is
[C-exact], certificate O2F-85): `C₀ = 0` or case (L). -/
def SecondPairConst : Prop := ∀ (l μ : Fin 4 → K) (κ J κt : Fin 2 → Fin 2 → K), Pat1c l μ →
  Pat2 l μ →
  PairCons (bRule l ![0, 0, 0] κ) (X 7 * aForm μ 0 J + c0Z κt) → κt = 0 ∨ TypeL l ![0, 0, 0] κ

/-- **O2F-86d. Second pair, Möbius exit, `K′ = 0`** (Props 65.10, 86.7): the lower rule is of type
(L). Not claimed on `g′ = 0` with level-two zero `{4}` or `{6}` (there Prop 87.4, rule level). -/
def SecondPairMob : Prop := ∀ (p₁ p₂ : K) (l μ : Fin 4 → K) (κ J Kd : Fin 2 → Fin 2 → K),
  p₁ ≠ 0 → p₂ ≠ 0 → Pat1 l μ → Pat2 l μ → ¬ (l 0 = 0 ∧ l 1 = 0 ∧ (l 2 = 0 ∨ l 2 + l 3 = 0)) →
  PairCons (bRule l ![0, p₁, 0] κ)
    ((X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd) → TypeL l ![0, p₁, 0] κ

/-! ## Rule-level predicates -/

variable {R : MvPolynomial (Fin 8) K}

/-- `g′ ≡ 0`: no level-one gradient (`P` vanishes on `Π₂`; the four patterns `{1,2,3} ∪ …`). -/
def ExitData.GZero (E : ExitData R) : Prop := E.lam 1 = 0 ∧ E.lam 2 = 0

/-- The lower rule is of type (L) at the generic level point (`λ_a | R_a`). -/
def IsTypeL (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K) : Prop :=
  Generic3 (fun a ↦ ∀ κ, jet R a (psiV m (a 1)) 2 = bRule (E.lamAt a) ![0, dpsi m (a 1), 0] κ →
    TypeL (E.lamAt a) ![0, dpsi m (a 1), 0] κ)

/-- `K ≡ 0`: the lower 2-jet is `X₇·λ` at the generic level point (constant exit). -/
def KZero (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K) : Prop :=
  Generic3 (fun a ↦ jet R a (psiV m (a 1)) 2 = X 7 * lamF (E.lamAt a))

/-- `C₀ ≡ 0`: the upper 3-jet is `X₇`-linear at the generic upper point (constant exit, `K′ = 0`). -/
def C0Zero (R : MvPolynomial (Fin 8) K) (m : Fin 4 → K) : Prop :=
  Generic3 (fun a ↦ jet R (upPt3 m a) (psiV m (a 2)) 3 =
    X 7 * pderiv 7 (jet R (upPt3 m a) (psiV m (a 2)) 3))

/-- A single level-one support: `ℓ_a = X₇ − ψ′(a₁)X_v` at the generic level point. -/
def SingleSupp (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K) (v : Fin 8) : Prop :=
  Generic3 (fun a ↦ jet R a (psiV m (a 1)) 2 = lamF (E.lamAt a) * (X 7 - C (dpsi m (a 1)) * X v))

/-- `N_v = γ(X_v)X₇ + δ(X_v)`. -/
def nV (m : Fin 4 → K) (v : Fin 8) : MvPolynomial (Fin 8) K :=
  (C (m 0) + C (m 1) * X v) * X 7 + (C (m 2) + C (m 3) * X v)

/-- `N(X₀, X_s) = γ(X₀)X_s + δ(X₀)`. -/
def nX0 (m : Fin 4 → K) (s : Fin 8) : MvPolynomial (Fin 8) K :=
  (C (m 0) + C (m 1) * X 0) * X s + (C (m 2) + C (m 3) * X 0)

/-- `w ∈ D₂ ⊗ K[X₀]`: depends on `X₀, X₄, X₅, X₆` only and vanishes on `X₄ = X₅ = X₆`. -/
def InD2X0 (w : MvPolynomial (Fin 8) K) : Prop :=
  w.vars ⊆ {0, 4, 5, 6} ∧ rename (fun i : Fin 8 ↦ if i = 5 ∨ i = 6 then (4 : Fin 8) else i) w = 0

/-- The other two level-one slots of `v ∈ {1, 2, 3}`. -/
def oth (v : Fin 8) : Fin 8 × Fin 8 := if v = 1 then (2, 3) else if v = 2 then (1, 3) else (1, 2)

/-! ## Rule-level Props (O2F-86e … O2F-86u) -/

/-- **O2F-86e. First pair at the rule** (from `FirstPairConst`/`FirstPairMob`, `FirstPairBridge`,
`LowNF`, `UpNF`, `PatGeneric`, and the dichotomy lemma `generic3_or`). -/
def FirstPairR : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → KpZero R m ∨ IsTypeL R E m

/-- **O2F-86f. Case (L) with a constant exit gives `K ≡ 0`** (Theorem 65.5/65.7 case (L) with
Lemma 56.1; Propositions 65.13, 86.5 for `g′ ≡ 0`). -/
def Prop86_5c : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m = 0 → IsTypeL R E m → KZero R E m

/-- **O2F-86g. Second pair at the rule, constant exit** (from `SecondPairConst`,
`SecondPairBridge`, `UpNF2c`). -/
def SecondPairConstR : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m = 0 → KpZero R m → C0Zero R m ∨ IsTypeL R E m

/-- **O2F-86h. Remark 47.1 at the rule**: `K′ = 0` and `C₀ ≡ 0` give `K ≡ 0` (`K = (a₂ − y*)K̃`,
`C₀ = 0 ⇔ K̃ = 0` on `M`, `K̃` free of `a₂`). -/
def Rem47_1c : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m = 0 → KpZero R m → C0Zero R m → KZero R E m

/-- **O2F-86i. `K ≡ 0` gives the factor `X₇ − y*`** (Lemma 45.1, O2F-72). -/
def KZeroDvd : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m = 0 → KZero R E m → ∃ y : K, (X 7 - C y) ∣ R

/-- **O2F-86j. Theorem 86.14 (constant exit)**: assembly of 86e–86i. -/
def ConstDvd : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m = 0 → ∃ y : K, (X 7 - C y) ∣ R

/-- **O2F-86k. Proposition 65.9**: Möbius exit, `g′ ≢ 0`, case (L) contradicts GA (exact tops on a
data line; O2F-66). -/
def Prop65_9 : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m ≠ 0 → ¬ E.GZero → IsTypeL R E m → False

/-- **O2F-86l. Second pair at the rule, Möbius exit** (from `SecondPairMob`, `SecondPairBridge`,
`UpNF2m`; not on `g′ ≡ 0` with level-two zero `{4}`/`{6}`). -/
def SecondPairMobR : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m ≠ 0 → KpZero R m →
    ¬ (E.GZero ∧ (E.lam 4 = 0 ∨ E.lam 6 = 0)) → IsTypeL R E m

/-- **O2F-86m. Proposition 86.8 (corrected route)**: Möbius, `g′ ≡ 0`, level-two part `∅` or `{5}`,
case (L): a single level-one support. -/
def Prop86_8R : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m ≠ 0 → E.GZero → E.lam 4 ≠ 0 → E.lam 6 ≠ 0 → IsTypeL R E m →
    ∃ v ∈ ({1, 2, 3} : Finset (Fin 8)), SingleSupp R E m v

/-- **O2F-86n. Proposition 86.9**: a single level-one support contradicts GA (`g′ ≡ 0`). -/
def Prop86_9 : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K) (v : Fin 8),
  S18Setting R E m → mobDet m ≠ 0 → E.GZero → SingleSupp R E m v →
    (v = 1 ∧ E.lam 6 ≠ 0) ∨ (v = 3 ∧ E.lam 4 ≠ 0) ∨ (v = 2 ∧ E.lam 4 ≠ 0 ∧ E.lam 6 ≠ 0) → False

/-- **O2F-86o. Proposition 87.2**: Möbius, `Z_lo = {1,2,3,4}`, case (L): `K′ = 0` and `v ∈ {2, 3}`. -/
def Prop87_2 : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m ≠ 0 → E.GZero → E.lam 4 = 0 → IsTypeL R E m →
    KpZero R m ∧ (SingleSupp R E m 2 ∨ SingleSupp R E m 3)

/-- **O2F-86p. Proposition 87.4**: Möbius, `Z_lo = {1,2,3,4}`, `K′ = 0`: case (L). -/
def Prop87_4 : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m ≠ 0 → E.GZero → E.lam 4 = 0 → KpZero R m → IsTypeL R E m

/-- **O2F-86q. Lemma 56.4 for a level-one slot** (as in Theorem 56.6 / Proposition 86.9):
`γ(X_v)·P = A·N_v + (X_p − X_v)(X_q − X_v)·w`, `w ∈ D₂ ⊗ K[X₀]`. -/
def WFormV : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K) (v : Fin 8),
  S18Setting R E m → mobDet m ≠ 0 → v ∈ ({1, 2, 3} : Finset (Fin 8)) → SingleSupp R E m v →
    ∃ w, InD2X0 w ∧ (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X (oth v).1 - X v) * (X (oth v).2 - X v) * w

/-- **O2F-86r. Proposition 86.11**: the cross-ratio family. -/
def Prop86_11 : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K) (v : Fin 8),
  S18Setting R E m → mobDet m ≠ 0 → E.GZero → v ∈ ({1, 2, 3} : Finset (Fin 8)) →
  (∃ w, InD2X0 w ∧ (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X (oth v).1 - X v) * (X (oth v).2 - X v) * w) →
    ∃ Q4 Q5 : MvPolynomial (Fin 8) K, Q4.vars ⊆ {1, 2, 3, 7} ∧ Q5.vars ⊆ {1, 2, 3, 7} ∧
      R = Q4 * (X 4 - X 6) * nX0 m 5 + Q5 * (X 5 - X 6) * nX0 m 4

/-- **O2F-86s. Proposition 87.3**: the cross-ratio family contains no rule of S1 (`v = 2, 3`,
`Z_lo = {1,2,3,4}`). -/
def Prop87_3 : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K) (v : Fin 8),
  S18Setting R E m → mobDet m ≠ 0 → E.GZero → E.lam 4 = 0 → (v = 2 ∨ v = 3) →
  (∃ w, InD2X0 w ∧ (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X (oth v).1 - X v) * (X (oth v).2 - X v) * w) →
  (∃ Q4 Q5 : MvPolynomial (Fin 8) K, Q4.vars ⊆ {1, 2, 3, 7} ∧ Q5.vars ⊆ {1, 2, 3, 7} ∧
      R = Q4 * (X 4 - X 6) * nX0 m 5 + Q5 * (X 5 - X 6) * nX0 m 4) → False

/-- **O2F-86t. The direction reversal `σ = Symmetry.gen 2`** (slots `1 ↔ 3`, `4 ↔ 6`) maps the
setting to itself with the same `ψ`, and the pattern `{1,2,3,6}` to `{1,2,3,4}`. -/
def SigmaS18 : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → ∃ E' : ExitData (rename (Symmetry.gen 2) R),
    S18Setting (rename (Symmetry.gen 2) R) E' m ∧ (E'.GZero ↔ E.GZero) ∧
      (E'.lam 4 = 0 ↔ E.lam 6 = 0) ∧ (E'.lam 6 = 0 ↔ E.lam 4 = 0)

/-- **O2F-86u. Theorems 65.11, 86.10, 87.5**: the exit is constant (assembly of 86b–86t). -/
def ExitConst : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m = 0

/-! ## O2F-86z: dichotomies at the generic point -/

/-- `A` is, on a dense open set, the common zero set of a family of polynomials. -/
def ClosedGen (A : (Fin 3 → K) → Prop) : Prop :=
  ∃ g : MvPolynomial (Fin 3) K, g ≠ 0 ∧ ∃ F : Set (MvPolynomial (Fin 3) K),
    ∀ a, eval a g ≠ 0 → (A a ↔ ∀ f ∈ F, eval a f = 0)

/-- **O2F-86z.** If `A ∨ B` holds at the generic point and `A`, `B` are closed on a dense open set,
then `A` or `B` holds at the generic point (`K[a₀, a₁, a₂]` is a domain, `K` infinite). -/
theorem generic3_or [Infinite K] {A B : (Fin 3 → K) → Prop} (hA : ClosedGen A) (hB : ClosedGen B)
    (h : Generic3 (fun a ↦ A a ∨ B a)) : Generic3 A ∨ Generic3 B := by
  obtain ⟨gA, hgA, FA, hFA⟩ := hA
  obtain ⟨gB, hgB, FB, hFB⟩ := hB
  obtain ⟨g, hg, hAB⟩ := h
  by_cases hA0 : ∀ f ∈ FA, f = 0
  · exact Or.inl ⟨gA, hgA, fun a ha ↦ (hFA a ha).2 fun f hf ↦ by simp [hA0 f hf]⟩
  by_cases hB0 : ∀ f ∈ FB, f = 0
  · exact Or.inr ⟨gB, hgB, fun a ha ↦ (hFB a ha).2 fun f hf ↦ by simp [hB0 f hf]⟩
  push Not at hA0 hB0
  obtain ⟨fA, hfA, hfA0⟩ := hA0
  obtain ⟨fB, hfB, hfB0⟩ := hB0
  exfalso
  have hG : gA * gB * g * fA * fB ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨⟨hgA, hgB⟩, hg⟩, hfA0⟩, hfB0⟩
  obtain ⟨a, ha⟩ : ∃ a, eval a (gA * gB * g * fA * fB) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hG (MvPolynomial.funext fun a ↦ by simpa using hc a)
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
  obtain ⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, ha5⟩ := ha
  rcases hAB a ha3 with hA' | hB'
  · exact ha4 (((hFA a ha1).1 hA') fA hfA)
  · exact ha5 (((hFB a ha2).1 hB') fB hfB)

/-! ## The assembly -/

theorem not_isUnit_X7_sub_C (y : K) : ¬ IsUnit (X 7 - C y : MvPolynomial (Fin 8) K) := by
  intro h
  obtain ⟨c, -, hc⟩ := (isUnit_iff_eq_C_of_isReduced).mp h
  have h1 := congrArg (pderiv (7 : Fin 8)) hc
  simp at h1

theorem zero_not_mem_vars_X7_sub_C (y : K) : (0 : Fin 8) ∉ (X 7 - C y : MvPolynomial (Fin 8) K).vars := by
  intro h
  have h1 := (vars_sub_subset (p := (X 7 : MvPolynomial (Fin 8) K)) (q := C y)) h
  rw [Finset.mem_union, vars_X, vars_C] at h1
  simp at h1

/-- **O2F-86 (assembly): Corollary 87.6 from the named Props.** -/
theorem s1_8_of (h1 : Lemma65_1a (K := K)) (hE : ExitConst (K := K)) (hD : ConstDvd (K := K)) :
    S1_8 (K := K) := by
  intro R hR hirr hfull hG hord hC E hE0 hZ
  obtain ⟨m, hm⟩ := h1 R hR hirr hfull hG hord hC E hE0 hZ
  have hS : S18Setting R E m := ⟨hR, hirr, hfull, hG, hord, hC, hE0, hZ, hm⟩
  obtain ⟨y, hy⟩ := hD R E m hS (hE R E m hS)
  exact false_of_dvd_missing hy (not_isUnit_X7_sub_C y) ⟨0, zero_not_mem_vars_X7_sub_C y⟩ hirr hfull

end

end IntegrableSystems.CubeType.O2ConjS1
