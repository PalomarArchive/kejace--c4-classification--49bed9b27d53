module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1LevelScale
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin2
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFLow

/-!
# The "no moduli" reduction for the eight classes of Theorem 55.1 (O2F-84)

Jet tower §55; note `scripts/cas/o2-conjS1/results/class-orbit-note.txt`. For a pair of lower and
upper blow-up rules `bRule l e κ`, `bRule l′ e′ κ′` whose `λ`-vectors `l`, `l′` lie in one of the eight
classes, a level scaling with nonzero rule factors maps the pair to the representative of the class
(`classRep_of_blocks`), and the dichotomy (U)/(L) is invariant (`classRep_scale`).

* `ClassRep L L′`: the dichotomy for the pairs of rules with `λ`-vectors `L`, `L′` (the statement that the
  certificates of `class_cert.py` prove at the representatives).
* `deg_of_bRule_eq`: `bRule l e κ = lamLin l * q`, `l ≠ 0`, gives `deg q ≤ 1`.
* `classRep_scale`: `ClassRep L L′` for the level-scaled vectors gives the dichotomy for `l`, `l′`.
* `classRep_of_blocks`: the scalings of the explicit orbit map (`s₀ = s₃ = s₄ = 1`,
  `s₂ = β′/α′`, `s₁ = s₂β/α`, `c = 1/(βs₂)`, `c′ = 1/β′`) for blocks `l = (αr₁, βr₂)`, `l′ = (α′r₁′, β′r₂′)`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2Thm12Pair

noncomputable section

variable {K : Type*} [Field K]

/-- **The dichotomy of Theorem 55.1 for the rules with `λ`-vectors `L`, `L′`:** upper rule trivial (U), or
`λ` divides the lower rule (L). -/
def ClassRep (L L' : Fin 4 → K) : Prop := ∀ (e e' : Fin 3 → K) (κ κ' : Fin 2 → Fin 2 → K),
  PairCons (bRule L e κ) (bRule L' e' κ') →
    (e' = 0 ∧ κ' = 0) ∨ ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧ bRule L e κ = lamLin L * ℓ

theorem deg_of_bRule_eq {l : Fin 4 → K} {e : Fin 3 → K} {κ : Fin 2 → Fin 2 → K}
    {q : MvPolynomial (Fin 8) K} (hl : l ≠ 0) (h : bRule l e κ = lamLin l * q) : q.totalDegree ≤ 1 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  have hlam := lamLin_ne_zero hl
  have hlt : (lamLin l).totalDegree = 1 := (isHomogeneous_lamLin l).totalDegree hlam
  have hbt : (bRule l e κ).totalDegree ≤ 2 := (isHomogeneous_bRule l e κ).totalDegree_le
  have := totalDegree_mul_of_isDomain hlam hq0
  rw [← h, hlt] at this
  omega

/-- The inverse level scaling undoes the level scaling. -/
theorem aeval_scale_inv (a : Fin 8 → K) (ha : ∀ v, a v ≠ 0) (P : MvPolynomial (Fin 8) K) :
    aeval (fun v ↦ C (a v)⁻¹ * X v) (aeval (fun v ↦ C (a v) * X v) P) = P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have h : (C (a i)⁻¹ : MvPolynomial (Fin 8) K) * C (a i) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ (ha i), C_1]
    simp only [map_mul, aeval_X, aeval_C, algebraMap_eq, hp]
    linear_combination (p * X i) * h

/-- **The dichotomy is invariant under level scalings.** If the pair `(L, L′)` of the level-scaled vectors has
the dichotomy, so has the pair `(l, l′)`. -/
theorem classRep_scale [CharZero K] {L L' : Fin 4 → K} (hR : ClassRep L L') {l l' : Fin 4 → K}
    (hl : l ≠ 0) (s : Fin 5 → K) (hs : ∀ i, s i ≠ 0) (c c' : K) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hL : L = ![c * s 1 * s 3 * l 0, c * s 1 * s 3 * l 1, c * s 2 * s 3 * l 2, c * s 2 * s 3 * l 3])
    (hL' : L' = ![c' * s 2 * s 4 * l' 0, c' * s 2 * s 4 * l' 1, c' * s 3 * s 4 * l' 2,
      c' * s 3 * s 4 * l' 3])
    {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K} (h : PairCons (bRule l e κ) (bRule l' e' κ')) :
    (e' = 0 ∧ κ' = 0) ∨ ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧ bRule l e κ = lamLin l * ℓ := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hP := pairCons_levelScale (polyMA_bRule l e κ) (polyMA_bRule l' e' κ')
    (isHomogeneous_bRule l e κ) (isHomogeneous_bRule l' e' κ') h s c c'
  rw [cubePull_frame_zero_eq_aeval (polyMA_bRule l e κ),
    cubePull_frame_zero_eq_aeval (polyMA_bRule l' e' κ')] at hP
  have eσ : (fun v ↦ C (s (lvLo v)) * X v : Fin 8 → MvPolynomial (Fin 8) K) =
      fun v ↦ C (![s 0, s 1, s 2, s 3] (levelMap v)) * X v := by
    funext v; fin_cases v <;> rfl
  have eσ' : (fun v ↦ C (s (lvUp v)) * X v : Fin 8 → MvPolynomial (Fin 8) K) =
      fun v ↦ C (![s 1, s 2, s 3, s 4] (levelMap v)) * X v := by
    funext v; fin_cases v <;> rfl
  have eA : C c * aeval (fun v ↦ C (s (lvLo v)) * X v) (bRule l e κ) =
      bRule L ![e 0 * s 0 / s 3, e 1 * s 1 / s 3, e 2 * s 2 / s 3] (fun i j ↦ c * s 1 * s 2 * κ i j) := by
    rw [hL, eσ]; exact C_mul_aeval_bRule l e κ ![s 0, s 1, s 2, s 3] (hs 3) c
  have eB : C c' * aeval (fun v ↦ C (s (lvUp v)) * X v) (bRule l' e' κ') =
      bRule L' ![e' 0 * s 1 / s 4, e' 1 * s 2 / s 4, e' 2 * s 3 / s 4]
        (fun i j ↦ c' * s 2 * s 3 * κ' i j) := by
    rw [hL', eσ']; exact C_mul_aeval_bRule l' e' κ' ![s 1, s 2, s 3, s 4] (hs 4) c'
  rw [eA, eB] at hP
  rcases hR _ _ _ _ hP with ⟨he, hk⟩ | ⟨ℓ, hdeg, hℓ⟩
  · left
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ funext fun j ↦ ?_⟩
    · have := congrFun he i
      fin_cases i <;> simp [hs] at this ⊢ <;> assumption
    · have := congrFun (congrFun hk i) j
      simpa [hc', hs] using this
  · right
    set τ : Fin 8 → MvPolynomial (Fin 8) K := fun v ↦ C (s (lvLo v))⁻¹ * X v with hτ
    have hs' : ∀ v, s (lvLo v) ≠ 0 := fun v ↦ hs _
    have h1 := congrArg (aeval τ) (eA.trans hℓ)
    rw [map_mul, map_mul, aeval_C, algebraMap_eq,
      aeval_scale_inv (fun v ↦ s (lvLo v)) hs' (bRule l e κ)] at h1
    have hlam : aeval τ (lamLin L) = C (c * s 3) * lamLin l := by
      have i1 : (C (s 1)⁻¹ : MvPolynomial (Fin 8) K) * C (s 1) = 1 := by
        rw [← C_mul, inv_mul_cancel₀ (hs 1), C_1]
      have i2 : (C (s 2)⁻¹ : MvPolynomial (Fin 8) K) * C (s 2) = 1 := by
        rw [← C_mul, inv_mul_cancel₀ (hs 2), C_1]
      simp only [lamLin, hL, hτ, map_add, map_mul, map_sub, aeval_X, aeval_C, algebraMap_eq,
        lvLo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (C c * C (s 3) * C (l 0) * (X 1 - X 3) + C c * C (s 3) * C (l 1) * (X 2 - X 3)) * i1 +
        (C c * C (s 3) * C (l 2) * (X 4 - X 6) + C c * C (s 3) * C (l 3) * (X 5 - X 6)) * i2
    rw [hlam] at h1
    have hEq : bRule l e κ = lamLin l * (C (s 3) * aeval τ ℓ) := by
      refine mul_left_cancel₀ (show (C c : MvPolynomial (Fin 8) K) ≠ 0 from by
        rw [Ne, C_eq_zero]; exact hc) ?_
      rw [h1, C_mul]; ring
    exact ⟨C (s 3) * aeval τ ℓ, deg_of_bRule_eq hl hEq, hEq⟩

/-- **The orbit map of the "no moduli" classes** (identity 2 of the note): `l = (α·(a₀, a₁), β·(b₀, b₁))`,
`l′ = (α′·(a₀′, a₁′), β′·(b₀′, b₁′))` with nonzero `α, β, α′, β′` is scaled to the representative
`(a, b)`, `(a′, b′)` by `s = (1, s₁, s₂, 1, 1)`, `s₂ = β′/α′`, `s₁ = s₂β/α`, `c = 1/(βs₂)`, `c′ = 1/β′`. -/
theorem classRep_of_blocks [CharZero K] {a b a' b' : Fin 2 → K}
    (hR : ClassRep ![a 0, a 1, b 0, b 1] ![a' 0, a' 1, b' 0, b' 1]) {l l' : Fin 4 → K} (hl : l ≠ 0)
    {α β α' β' : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hα' : α' ≠ 0) (hβ' : β' ≠ 0)
    (hl1 : l = ![α * a 0, α * a 1, β * b 0, β * b 1])
    (hl2 : l' = ![α' * a' 0, α' * a' 1, β' * b' 0, β' * b' 1])
    {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K} (h : PairCons (bRule l e κ) (bRule l' e' κ')) :
    (e' = 0 ∧ κ' = 0) ∨ ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧ bRule l e κ = lamLin l * ℓ := by
  set s2 : K := β' / α' with hs2
  set s1 : K := s2 * β / α with hs1
  have h2 : s2 ≠ 0 := div_ne_zero hβ' hα'
  have h1 : s1 ≠ 0 := div_ne_zero (mul_ne_zero h2 hβ) hα
  refine classRep_scale hR hl ![1, s1, s2, 1, 1] ?_ (1 / (β * s2)) (1 / β') ?_ ?_ ?_ ?_ h
  · intro i; fin_cases i <;> simp [h1, h2]
  · simp [hβ, h2]
  · simp [hβ']
  · rw [hl1]; ext i; fin_cases i <;> simp [hs1] <;> field_simp
  · rw [hl2]; ext i; fin_cases i <;> simp [hs2] <;> field_simp

end

end IntegrableSystems.CubeType.O2ConjS1
